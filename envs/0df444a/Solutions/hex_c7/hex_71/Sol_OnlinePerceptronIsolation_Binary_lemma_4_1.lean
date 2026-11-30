-- Prove2me | solution 1 for OnlinePerceptronIsolation.Binary.lemma_4_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T10:18:29.475403+00:00
-- url     : https://prove2.me/submissions/d797a0d9-99ff-4629-b1b2-71e50911f8f7

import Mathlib
import Definitions.hex_c0.hex_fd.Def_OnlinePerceptronIsolation_Binary_SuffixBaseline
import Definitions.hex_8f.hex_37.Def_OnlinePerceptronIsolation_Binary_Harmonic
set_option autoImplicit false
open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace P2L41
open OnlinePerceptronIsolation.Binary

/-- sign vector from booleans -/
noncomputable def sv {n : ℕ} (s : Fin n → Bool) : Fin n → ℝ := fun i => if s i then 1 else -1

lemma isSolution_signing {m n : ℕ} {G : Fin m × Fin n → ℝ} {κ : ℝ} {τ : Fin n → ℝ}
    (h : IsSolution G κ τ) : ∃ s, sv s = τ := by
  refine ⟨fun i => decide (τ i = 1), ?_⟩
  funext i
  rcases h.1 i with h1 | h1
  · simp [sv, h1]
  · have : ¬ ((-1 : ℝ) = 1) := by norm_num
    simp [sv, h1, this]

lemma hamming_self {n : ℕ} (τ : Fin n → ℝ) : hamming τ τ = 0 := by
  unfold hamming; simp

lemma isIsolated_iff {m n : ℕ} (G : Fin m × Fin n → ℝ) (κ h : ℝ) (τ : Fin n → ℝ) :
    IsIsolated G κ h τ ↔ IsSolution G κ τ ∧ 0 ≤ h ∧
      ∀ s : Fin n → Bool, IsSolution G κ (sv s) → (hamming τ (sv s) : ℝ) ≤ h → sv s = τ := by
  constructor
  · rintro ⟨hs, hiso⟩
    refine ⟨hs, ?_, fun s h1 h2 => (hiso (sv s)).1 ⟨h1, h2⟩⟩
    have := ((hiso τ).2 rfl).2
    simpa [hamming_self] using this
  · rintro ⟨hs, h0, hall⟩
    refine ⟨hs, fun τ' => ⟨fun ⟨h1, h2⟩ => ?_, fun he => ?_⟩⟩
    · obtain ⟨s, rfl⟩ := isSolution_signing h1
      exact hall s h1 h2
    · subst he; exact ⟨hs, by simp [hamming_self, h0]⟩

lemma measurable_isSolution {m n : ℕ} (κ : ℝ) (τ : Fin n → ℝ) :
    Measurable fun G : Fin m × Fin n → ℝ => IsSolution G κ τ := by
  unfold IsSolution
  refine Measurable.and measurable_const (Measurable.forall fun j => ?_)
  exact measurableSet_setOfPred.1 (measurableSet_le measurable_const (by fun_prop))

lemma measurable_isIsolated {m n : ℕ} (κ h : ℝ) (τ : Fin n → ℝ) :
    Measurable fun G : Fin m × Fin n → ℝ => IsIsolated G κ h τ := by
  have : (fun G : Fin m × Fin n → ℝ => IsIsolated G κ h τ) = fun G => IsSolution G κ τ ∧ 0 ≤ h ∧
      ∀ s : Fin n → Bool, IsSolution G κ (sv s) → (hamming τ (sv s) : ℝ) ≤ h → sv s = τ := by
    funext G; exact propext (isIsolated_iff G κ h τ)
  rw [this]
  exact (measurable_isSolution κ τ).and (measurable_const.and
    (Measurable.forall fun s => (measurable_isSolution κ (sv s)).imp measurable_const))

/-- column permutation of a matrix -/
lemma isSolution_comp {m n : ℕ} (q : Equiv.Perm (Fin n)) (G : Fin m × Fin n → ℝ) (κ : ℝ)
    (τ : Fin n → ℝ) :
    IsSolution (fun ij => G (ij.1, q ij.2)) κ (τ ∘ q) ↔ IsSolution G κ τ := by
  unfold IsSolution IsSigning
  have hs : ∀ j : Fin m, (∑ i : Fin n, G (j, q i) * (τ ∘ q) i) = ∑ i : Fin n, G (j, i) * τ i :=
    fun j => Equiv.sum_comp q (fun i => G (j, i) * τ i)
  simp only [hs]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨q.forall_congr_right.1 h1, h2⟩
  · rintro ⟨h1, h2⟩
    exact ⟨q.forall_congr_right.2 h1, h2⟩

lemma hamming_comp {n : ℕ} (q : Equiv.Perm (Fin n)) (τ τ' : Fin n → ℝ) :
    hamming (τ ∘ q) (τ' ∘ q) = hamming τ τ' := by
  unfold hamming
  refine Finset.card_bij (fun i _ => q i) ?_ ?_ ?_
  · intro i hi; simpa using hi
  · intro i _ j _ hij; exact q.injective hij
  · intro j hj
    exact ⟨q.symm j, by simpa using hj, by simp⟩

lemma isIsolated_comp {m n : ℕ} (q : Equiv.Perm (Fin n)) (G : Fin m × Fin n → ℝ) (κ h : ℝ)
    (τ : Fin n → ℝ) (hG : IsIsolated G κ h τ) :
    IsIsolated (fun ij => G (ij.1, q ij.2)) κ h (τ ∘ q) := by
  refine ⟨(isSolution_comp q G κ τ).2 hG.1, fun τ' => ?_⟩
  have hτ' : τ' = (τ' ∘ q.symm) ∘ q := by funext i; simp
  rw [hτ', isSolution_comp, hamming_comp]
  constructor
  · intro hh
    have := (hG.2 (τ' ∘ q.symm)).1 hh
    rw [this]
  · intro he
    have : τ' ∘ q.symm = τ := by
      funext i
      have := congrFun he (q.symm i)
      simpa using this
    rw [this]
    exact (hG.2 τ).2 rfl

section main
variable {m n : ℕ} (A : Fin n → (Fin m × Fin n → ℝ) → ℝ) (κ h : ℝ)

/-- `E_r`: some isolated solution extends the committed prefix of length `n - r`. -/
def Ev (r : ℕ) : Set (Fin m × Fin n → ℝ) :=
  {G | ∃ τ, IsIsolated G κ h τ ∧ ∀ i : Fin n, i.val < n - r → τ i = A i G}

/-- `B_{r,i}`: `E_r` holds and the baseline sign of column `i` differs from the isolated completion. -/
def Bset (r : ℕ) (i : Fin n) : Set (Fin m × Fin n → ℝ) :=
  {G | ∃ τ, IsIsolated G κ h τ ∧ (∀ j : Fin n, j.val < n - r → τ j = A j G) ∧
    suffixBaseline A r G i ≠ τ i}

lemma Ev_measurable (hA : ABPOnline.IsOnlineAlg m n A) (r : ℕ) :
    MeasurableSet (Ev A κ h r) := by
  have : Ev A κ h r = {G | ∃ s : Fin n → Bool, IsIsolated G κ h (sv s) ∧
      ∀ i : Fin n, i.val < n - r → sv s i = A i G} := by
    ext G; constructor
    · rintro ⟨τ, hτ, hp⟩
      obtain ⟨s, rfl⟩ := isSolution_signing hτ.1
      exact ⟨s, hτ, hp⟩
    · rintro ⟨s, hs, hp⟩; exact ⟨sv s, hs, hp⟩
  rw [this]
  refine measurableSet_setOfPred.2 (Measurable.exists fun s => (measurable_isIsolated κ h _).and
    (Measurable.forall fun i => Measurable.imp measurable_const ?_))
  exact measurableSet_setOfPred.1 (measurableSet_eq_fun measurable_const (hA i).2.1)

lemma Ev_mono {r r' : ℕ} (hr : r ≤ r') : Ev A κ h r ⊆ Ev A κ h r' := by
  rintro G ⟨τ, hτ, hp⟩
  exact ⟨τ, hτ, fun i hi => hp i (by omega)⟩

lemma sb_prefix (r : ℕ) (hr : 0 < r) (hrn : r ≤ n) (G : Fin m × Fin n → ℝ) (k : Fin n)
    (hk : k.val < n - r) : suffixBaseline A r G k = A k G := by
  unfold suffixBaseline
  rw [dif_pos ⟨hrn, by omega⟩, if_pos hk]

lemma sb_suffix (r : ℕ) (hr : 0 < r) (hrn : r ≤ n) (G : Fin m × Fin n → ℝ) (k : Fin n)
    (hk : ¬ k.val < n - r) : suffixBaseline A r G k = A ⟨n - r, by omega⟩ (fun ij =>
      if ij.2.val < n - r then G ij else if ij.2.val = n - r then G (ij.1, k) else 0) := by
  unfold suffixBaseline
  rw [dif_pos ⟨hrn, by omega⟩, if_neg hk]

/-- Claim (4.7). -/
lemma mismatch_subset (r : ℕ) (hr : 0 < r) (hrn : r ≤ n) :
    {G | IsIsolated G κ h (fun i => A i G) ∧ (fun i => A i G) ≠ suffixBaseline A r G} ⊆
      ⋃ k : Fin r, Bset A κ h r ⟨n - r + k.val, by omega⟩ := by
  rintro G ⟨hiso, hne⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  by_cases hk : i.val < n - r
  · exact absurd (sb_prefix A r hr hrn G i hk).symm hi
  · refine Set.mem_iUnion.2 ⟨⟨i.val - (n - r), by omega⟩, ?_⟩
    have hi' : (⟨n - r + (i.val - (n - r)), by omega⟩ : Fin n) = i := Fin.ext (by simp; omega)
    simp only [hi']
    exact ⟨fun i => A i G, hiso, fun j _ => rfl, fun h' => hi h'.symm⟩

/-- the column permutation as a measure-preserving equivalence. -/
noncomputable def colPerm (q : Equiv.Perm (Fin n)) :
    (Fin m × Fin n → ℝ) ≃ᵐ (Fin m × Fin n → ℝ) :=
  MeasurableEquiv.arrowCongr' (Equiv.prodCongr (Equiv.refl (Fin m)) q) (MeasurableEquiv.refl ℝ)

lemma colPerm_apply (q : Equiv.Perm (Fin n)) (G : Fin m × Fin n → ℝ) :
    colPerm (m := m) q G = fun ij => G (ij.1, q.symm ij.2) := by
  rfl

lemma colPerm_preserving (q : Equiv.Perm (Fin n)) :
    MeasurePreserving (colPerm (m := m) q) (ABPOnline.gaussMat m n) (ABPOnline.gaussMat m n) := by
  unfold ABPOnline.gaussMat colPerm
  exact measurePreserving_arrowCongr' _ _ _ _ (fun _ => MeasurePreserving.id _)

/-- exchangeability: `B_{r,i}` is mapped into `B_{r,1}` by a column permutation fixing the prefix. -/
lemma Bset_transport (hA : ABPOnline.IsOnlineAlg m n A) (r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    (i : Fin n) (hi : ¬ i.val < n - r) (q : Equiv.Perm (Fin n))
    (hq : ∀ j : Fin n, j.val < n - r → q j = j) (hqi : q ⟨n - r, by omega⟩ = i)
    (G : Fin m × Fin n → ℝ) (hG : G ∈ Bset A κ h r i) :
    (fun ij => G (ij.1, q ij.2)) ∈ Bset A κ h r ⟨n - r, by omega⟩ := by
  obtain ⟨τ, hτ, hpre, hne⟩ := hG
  refine ⟨τ ∘ q, isIsolated_comp q G κ h τ hτ, fun j hj => ?_, ?_⟩
  · simp only [Function.comp, hq j hj]
    rw [hpre j hj]
    refine (hA j).2.2 _ _ (fun a c hc => ?_)
    simp [hq c (by have := Fin.le_def.1 hc; omega)]
  · have hi0 : ¬ (⟨n - r, by omega⟩ : Fin n).val < n - r := by simp
    rw [sb_suffix A r hr hrn _ _ hi0]
    rw [sb_suffix A r hr hrn _ _ hi] at hne
    convert hne using 2
    · congr 1
      funext ij
      by_cases h1 : ij.2.val < n - r
      · simp [h1, hq ij.2 h1]
      · simp [h1, hqi]
    · simp [hqi]

/-- (4.9): `B_{r,1} ⊆ E_r \ E_{r-1}`. -/
lemma Bset_first_subset (hA : ABPOnline.IsOnlineAlg m n A) (r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    (hrh : (r : ℝ) ≤ h) :
    Bset A κ h r ⟨n - r, by omega⟩ ⊆ Ev A κ h r \ Ev A κ h (r - 1) := by
  rintro G ⟨τ, hτ, hpre, hne⟩
  refine ⟨⟨τ, hτ, hpre⟩, ?_⟩
  rintro ⟨τ', hτ', hpre'⟩
  -- the two isolated solutions agree on the prefix, so they are equal
  have hham : hamming τ τ' ≤ r := by
    unfold hamming
    calc (Finset.univ.filter fun i => τ i ≠ τ' i).card
        ≤ (Finset.univ.image (fun k : Fin r => (⟨n - r + k.val, by omega⟩ : Fin n))).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          by_cases hk : i.val < n - r
          · exact absurd (by rw [hpre i hk, hpre' i (by omega)]) hi
          · exact ⟨⟨i.val - (n - r), by omega⟩, Fin.ext (by simp; omega)⟩
      _ ≤ (Finset.univ : Finset (Fin r)).card := Finset.card_image_le
      _ = r := by simp
  have heq : τ' = τ := (hτ.2 τ').1 ⟨hτ'.1, le_trans (by exact_mod_cast hham) hrh⟩
  subst heq
  apply hne
  have hi0 : ¬ (⟨n - r, by omega⟩ : Fin n).val < n - r := by simp
  rw [sb_suffix A r hr hrn _ _ hi0, hpre' ⟨n - r, by omega⟩ (by simp; omega)]
  refine (hA _).2.2 _ _ (fun a c hc => ?_)
  have hc' := Fin.le_def.1 hc
  simp only at hc'
  by_cases h1 : c.val < n - r
  · simp [h1]
  · have h2 : c.val = n - r := by omega
    have h3 : c = ⟨n - r, by omega⟩ := Fin.ext h2
    simp [h1, h2, h3]

/-- (4.12): `P(Success ∩ Match_rᶜ) ≤ r (P(E_r) - P(E_{r-1}))`. -/
lemma mismatch_le (hA : ABPOnline.IsOnlineAlg m n A) (r : ℕ) (hr : 0 < r) (hrn : r ≤ n)
    (hrh : (r : ℝ) ≤ h) :
    mismatchSuccess A κ h r ≤
      r * ((ABPOnline.gaussMat m n).real (Ev A κ h r) -
        (ABPOnline.gaussMat m n).real (Ev A κ h (r - 1))) := by
  have : IsProbabilityMeasure (ABPOnline.gaussMat m n) := by
    unfold ABPOnline.gaussMat; infer_instance
  set μ := ABPOnline.gaussMat m n
  have hB1 : μ.real (Bset A κ h r ⟨n - r, by omega⟩) ≤
      μ.real (Ev A κ h r) - μ.real (Ev A κ h (r - 1)) := by
    rw [← measureReal_sdiff (Ev_mono A κ h (by omega)) (Ev_measurable A κ h hA _)]
    exact measureReal_mono (Bset_first_subset A κ h hA r hr hrn hrh)
  have hBi : ∀ k : Fin r, μ.real (Bset A κ h r ⟨n - r + k.val, by omega⟩) ≤
      μ.real (Bset A κ h r ⟨n - r, by omega⟩) := by
    intro k
    set i : Fin n := ⟨n - r + k.val, by omega⟩
    set i0 : Fin n := ⟨n - r, by omega⟩
    have hi : ¬ i.val < n - r := by simp [i]
    have hT := colPerm_preserving (m := m) (Equiv.swap i i0)
    have hsub : Bset A κ h r i ⊆ (colPerm (m := m) (Equiv.swap i i0)) ⁻¹'
        Bset A κ h r i0 := by
      intro G hG
      simp only [Set.mem_preimage, colPerm_apply, Equiv.symm_swap]
      refine Bset_transport A κ h hA r hr hrn i hi (Equiv.swap i i0) (fun j hj => ?_) ?_ G hG
      · exact Equiv.swap_apply_of_ne_of_ne (fun e => by subst e; simp [i] at hj)
          (fun e => by subst e; simp [i0] at hj)
      · exact Equiv.swap_apply_right i i0
    calc μ.real (Bset A κ h r i) ≤ μ.real ((colPerm (m := m) (Equiv.swap i i0)) ⁻¹'
          Bset A κ h r i0) := measureReal_mono hsub
      _ = μ.real (Bset A κ h r i0) := by
          simp only [measureReal_def]; rw [hT.measure_preimage_equiv]
  calc mismatchSuccess A κ h r
      ≤ μ.real (⋃ k : Fin r, Bset A κ h r ⟨n - r + k.val, by omega⟩) :=
        measureReal_mono (mismatch_subset A κ h r hr hrn)
    _ ≤ ∑ k : Fin r, μ.real (Bset A κ h r ⟨n - r + k.val, by omega⟩) :=
        measureReal_iUnion_fintype_le _
    _ ≤ ∑ _k : Fin r, (μ.real (Ev A κ h r) - μ.real (Ev A κ h (r - 1))) :=
        Finset.sum_le_sum fun k _ => (hBi k).trans hB1
    _ = r * (μ.real (Ev A κ h r) - μ.real (Ev A κ h (r - 1))) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

lemma telescope (f : ℕ → ℝ) (a : ℕ) (ha : 1 ≤ a) (ℓ : ℕ) (hℓ : a - 1 ≤ ℓ) :
    ∑ r ∈ Finset.Icc a ℓ, (f r - f (r - 1)) = f ℓ - f (a - 1) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => rw [Finset.Icc_eq_empty (by omega)]; simp
  | succ ℓ hℓ ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp

/-- averaging (4.13)–(4.17). -/
lemma exists_r (hA : ABPOnline.IsOnlineAlg m n A) (a ℓ : ℕ) (ha : 1 ≤ a) (haℓ : a ≤ ℓ)
    (hℓn : ℓ ≤ n) (hℓh : (ℓ : ℝ) ≤ h) :
    ∃ r ∈ Finset.Icc a ℓ, mismatchSuccess A κ h r ≤ (∑ k ∈ Finset.Icc a ℓ, (1 : ℝ) / k)⁻¹ := by
  have : IsProbabilityMeasure (ABPOnline.gaussMat m n) := by
    unfold ABPOnline.gaussMat; infer_instance
  set μ := ABPOnline.gaussMat m n
  set H := ∑ k ∈ Finset.Icc a ℓ, (1 : ℝ) / k
  have hne : (Finset.Icc a ℓ).Nonempty := Finset.nonempty_Icc.2 haℓ
  have hHpos : 0 < H := Finset.sum_pos (fun k hk => by
    have : 1 ≤ k := le_trans ha (Finset.mem_Icc.1 hk).1
    positivity) hne
  have hsum : ∑ r ∈ Finset.Icc a ℓ, mismatchSuccess A κ h r / r ≤
      ∑ r ∈ Finset.Icc a ℓ, H⁻¹ * (1 / (r : ℝ)) := by
    rw [← Finset.mul_sum, inv_mul_cancel₀ hHpos.ne']
    calc ∑ r ∈ Finset.Icc a ℓ, mismatchSuccess A κ h r / r
        ≤ ∑ r ∈ Finset.Icc a ℓ, (μ.real (Ev A κ h r) - μ.real (Ev A κ h (r - 1))) := by
          apply Finset.sum_le_sum
          intro r hr
          obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hr
          have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
          rw [div_le_iff₀ hrpos, mul_comm]
          exact mismatch_le A κ h hA r (by omega) (by omega)
            (le_trans (by exact_mod_cast h2) hℓh)
      _ = μ.real (Ev A κ h ℓ) - μ.real (Ev A κ h (a - 1)) :=
          telescope (fun r => μ.real (Ev A κ h r)) a ha ℓ (by omega)
      _ ≤ 1 := by
          have := measureReal_nonneg (μ := μ) (s := Ev A κ h (a - 1))
          have := measureReal_le_one (μ := μ) (s := Ev A κ h ℓ)
          linarith
  obtain ⟨r, hr, hle⟩ := Finset.exists_le_of_sum_le hne hsum
  refine ⟨r, hr, ?_⟩
  obtain ⟨h1, _⟩ := Finset.mem_Icc.1 hr
  have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  rw [mul_one_div, div_le_div_iff_of_pos_right hrpos] at hle
  exact hle

end main

/-! Harmonic window asymptotics. -/

noncomputable def hsum (x : ℕ) : ℝ := ∑ k ∈ Finset.Icc 1 x, (1 : ℝ) / k

lemma hsum_eq (x : ℕ) : hsum x = (harmonic x : ℝ) := by
  simp [hsum, harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast]

lemma window_eq (a : ℕ) (ha : 1 ≤ a) (ℓ : ℕ) (hℓ : a - 1 ≤ ℓ) :
    ∑ k ∈ Finset.Icc a ℓ, (1 : ℝ) / k = hsum ℓ - hsum (a - 1) := by
  induction ℓ, hℓ using Nat.le_induction with
  | base => rw [Finset.Icc_eq_empty (by omega)]; simp
  | succ ℓ hℓ ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih]
    simp only [hsum]
    rw [Finset.sum_Icc_succ_top (by omega)]
    ring

lemma window_lower (a ℓ : ℕ) (ha : 1 ≤ a) (haℓ : a ≤ ℓ) :
    Real.log (ℓ + 1) - 1 - Real.log a ≤ ∑ k ∈ Finset.Icc a ℓ, (1 : ℝ) / k := by
  rw [window_eq a ha ℓ (by omega), hsum_eq, hsum_eq]
  have h1 := log_add_one_le_harmonic ℓ
  have h2 := harmonic_le_one_add_log (a - 1)
  have h3 : Real.log ((a - 1 : ℕ) : ℝ) ≤ Real.log a := by
    rcases Nat.eq_zero_or_pos (a - 1) with h | h
    · rw [h]; simp; exact Real.log_nonneg (by exact_mod_cast ha)
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast (Nat.sub_le a 1))
  push_cast at h1
  linarith

lemma window_upper (a ℓ : ℕ) (ha : 1 ≤ a) (haℓ : a ≤ ℓ) :
    ∑ k ∈ Finset.Icc a ℓ, (1 : ℝ) / k ≤ 1 + Real.log ℓ - Real.log a := by
  rw [window_eq a ha ℓ (by omega), hsum_eq, hsum_eq]
  have h1 := harmonic_le_one_add_log ℓ
  have h2 := log_add_one_le_harmonic (a - 1)
  have h3 : ((a - 1 + 1 : ℕ) : ℝ) = a := by
    have : a - 1 + 1 = a := by omega
    rw [this]
  rw [h3] at h2
  linarith

end P2L41

open OnlinePerceptronIsolation.Binary P2L41 in
theorem solution (h : ℕ → ℝ) (a : ℕ → ℕ)
    (hgrowth : Tendsto h atTop atTop)
    (hsmall : ∀ᶠ n : ℕ in atTop, h n < n)
    (ha : ∀ n, 1 ≤ a n)
    (haratio : Tendsto (fun n => (a n : ℝ) / h n) atTop (𝓝 0)) :
    Asymptotics.IsTheta atTop (fun n => harmonicWindow (a n) (h n))
      (fun n => Real.log (h n / a n)) ∧
    Tendsto (fun n => (harmonicWindow (a n) (h n))⁻¹) atTop (𝓝 0) ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (m : ℕ) (κ : ℝ) (A : Fin n → (Fin m × Fin n → ℝ) → ℝ),
        ABPOnline.IsOnlineAlg m n A → ∃ r : ℕ,
          a n ≤ r ∧ r ≤ ⌊h n / 2⌋₊ ∧ (r : ℝ) < h n ∧ r < n ∧
            mismatchSuccess A κ (h n) r ≤ (harmonicWindow (a n) (h n))⁻¹ := by
  -- eventual regime: h ≥ 4, a ≤ h/4, h < n
  have hev4 : ∀ᶠ n in atTop, (4 : ℝ) ≤ h n := hgrowth.eventually_ge_atTop 4
  have hevq : ∀ᶠ n in atTop, (a n : ℝ) / h n ≤ 1 / 4 :=
    haratio.eventually (ge_mem_nhds (by norm_num))
  have hreg : ∀ᶠ n in atTop, (4 : ℝ) ≤ h n ∧ (a n : ℝ) ≤ h n / 4 ∧ h n < n := by
    filter_upwards [hev4, hevq, hsmall] with n h4 hq hs
    refine ⟨h4, ?_, hs⟩
    have hpos : 0 < h n := by linarith
    rw [div_le_iff₀ hpos] at hq
    linarith
  -- in the regime, a ≤ ⌊h/2⌋
  have hwin : ∀ n, (4 : ℝ) ≤ h n → (a n : ℝ) ≤ h n / 4 →
      a n ≤ ⌊h n / 2⌋₊ ∧ h n / 2 ≤ (⌊h n / 2⌋₊ : ℝ) + 1 ∧ (⌊h n / 2⌋₊ : ℝ) ≤ h n / 2 := by
    intro n h4 haq
    have hfl := Nat.lt_floor_add_one (h n / 2)
    have hfl2 := Nat.floor_le (show 0 ≤ h n / 2 by linarith)
    refine ⟨?_, hfl.le, hfl2⟩
    have : (a n : ℝ) ≤ ⌊h n / 2⌋₊ := by linarith
    exact_mod_cast this
  -- the ratio h/a → ∞, hence g := log(h/a) → ∞
  have hratio : Tendsto (fun n => h n / a n) atTop atTop := by
    have hpos : ∀ᶠ n in atTop, 0 < (a n : ℝ) / h n := by
      filter_upwards [hev4] with n h4
      have : (1 : ℝ) ≤ a n := by exact_mod_cast ha n
      positivity
    have h0 : Tendsto (fun n => (a n : ℝ) / h n) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨haratio, hpos⟩
    have := h0.inv_tendsto_nhdsGT_zero
    refine this.congr (fun n => ?_)
    simp [inv_div]
  have hg : Tendsto (fun n => Real.log (h n / a n)) atTop atTop :=
    Real.tendsto_log_atTop.comp hratio
  -- two-sided bounds
  have hbounds : ∀ᶠ n in atTop, Real.log (h n / a n) - 2 ≤ harmonicWindow (a n) (h n) ∧
      harmonicWindow (a n) (h n) ≤ 1 + Real.log (h n / a n) := by
    filter_upwards [hreg] with n ⟨h4, haq, _⟩
    obtain ⟨hal, hl1, hl2⟩ := hwin n h4 haq
    have ha1 : (1 : ℝ) ≤ a n := by exact_mod_cast ha n
    have hapos : (0 : ℝ) < a n := by linarith
    have hhpos : 0 < h n := by linarith
    have hlpos : (0 : ℝ) < ⌊h n / 2⌋₊ := by
      have : (1 : ℝ) ≤ a n := ha1
      have : (a n : ℝ) ≤ ⌊h n / 2⌋₊ := by exact_mod_cast hal
      linarith
    have hlog : Real.log (h n / a n) = Real.log (h n) - Real.log (a n) :=
      Real.log_div hhpos.ne' hapos.ne'
    unfold harmonicWindow
    constructor
    · have hlo := window_lower (a n) ⌊h n / 2⌋₊ (ha n) hal
      have : Real.log (h n) - Real.log 2 ≤ Real.log ((⌊h n / 2⌋₊ : ℝ) + 1) := by
        rw [← Real.log_div hhpos.ne' (by norm_num)]
        exact Real.log_le_log (by positivity) hl1
      have hl2' : Real.log 2 < 1 := by
        have := Real.log_two_lt_d9; linarith
      linarith
    · have hup := window_upper (a n) ⌊h n / 2⌋₊ (ha n) hal
      have : Real.log (⌊h n / 2⌋₊ : ℝ) ≤ Real.log (h n) :=
        Real.log_le_log hlpos (by linarith)
      linarith
  have hHtop : Tendsto (fun n => harmonicWindow (a n) (h n)) atTop atTop := by
    have : Tendsto (fun n => Real.log (h n / a n) - 2) atTop atTop :=
      tendsto_atTop_add_const_right _ _ hg
    exact tendsto_atTop_mono' atTop (hbounds.mono fun n hn => hn.1) this
  refine ⟨⟨?_, ?_⟩, tendsto_inv_atTop_zero.comp hHtop, ?_⟩
  · -- H = O(g)
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [hbounds, hg.eventually_ge_atTop 4] with n hn hgn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hn.1]),
      abs_of_nonneg (by linarith)]
    linarith [hn.2]
  · -- g = O(H)
    refine Asymptotics.IsBigO.of_bound 2 ?_
    filter_upwards [hbounds, hg.eventually_ge_atTop 4] with n hn hgn
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by linarith [hn.1]),
      abs_of_nonneg (by linarith)]
    linarith [hn.1]
  · obtain ⟨N, hN⟩ := eventually_atTop.1 hreg
    refine ⟨N, fun n hn m κ A hA => ?_⟩
    obtain ⟨h4, haq, hhn⟩ := hN n hn
    obtain ⟨hal, _, hl2⟩ := hwin n h4 haq
    have hlh : (⌊h n / 2⌋₊ : ℝ) ≤ h n := by linarith
    have hln : ⌊h n / 2⌋₊ < n := by
      have : (⌊h n / 2⌋₊ : ℝ) < n := by linarith
      exact_mod_cast this
    obtain ⟨r, hr, hle⟩ := exists_r A κ (h n) hA (a n) ⌊h n / 2⌋₊ (ha n) hal hln.le hlh
    obtain ⟨h1, h2⟩ := Finset.mem_Icc.1 hr
    refine ⟨r, h1, h2, ?_, by omega, hle⟩
    have : (r : ℝ) ≤ ⌊h n / 2⌋₊ := by exact_mod_cast h2
    linarith
