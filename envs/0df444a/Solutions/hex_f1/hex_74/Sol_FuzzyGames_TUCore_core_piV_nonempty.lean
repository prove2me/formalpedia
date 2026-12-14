-- Prove2me | solution 1 for FuzzyGames.TUCore.core_piV_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T12:42:03.692336+00:00
-- url     : https://prove2.me/submissions/616c1737-4c85-41b2-bd01-7f9d381e4a54

import Mathlib
import Definitions.hex_91.hex_84.Def_FuzzyGames_TUCore_Basic
set_option autoImplicit false
namespace FuzzyGames.TUCore

section aux
variable {n : ℕ} (𝒞 : FuzzyGames.NTUCore.CoalFamily n) (v : Finset (Fin n) → ℝ)

lemma bal_nonempty (τ : Fin n → ℝ) (hτ : 0 ≤ τ) :
    (FuzzyGames.NTUCore.balances 𝒞 τ).Nonempty := by
  classical
  refine ⟨fun A => ∑ j, if A = {j} then τ j else 0, ?_, ?_, ?_⟩
  · intro A
    exact Finset.sum_nonneg (fun j _ => by split_ifs; exact hτ j; exact le_rfl)
  · intro A hA
    apply Finset.sum_eq_zero
    intro j _
    rw [if_neg]
    rintro rfl
    exact hA (𝒞.singleton_mem j)
  · intro i
    rw [Finset.sum_comm]
    simp [Finset.sum_ite_eq', Finset.mem_filter, 𝒞.singleton_mem]

lemma bal_le (τ : Fin n → ℝ) (hτ : 0 ≤ τ) (m : Finset (Fin n) → ℝ)
    (hm : m ∈ FuzzyGames.NTUCore.balances 𝒞 τ) (A : Finset (Fin n)) (hA : A ∈ 𝒞.C) :
    m A ≤ ∑ j, τ j := by
  obtain ⟨hm0, hm1, hm2⟩ := hm
  have hne : A.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    rw [h] at hA
    exact 𝒞.empty_not_mem hA
  obtain ⟨i, hi⟩ := hne
  calc m A ≤ ∑ B ∈ 𝒞.C.filter (fun B => i ∈ B), m B :=
        Finset.single_le_sum (f := m) (fun B _ => hm0 B) (Finset.mem_filter.2 ⟨hA, hi⟩)
    _ = τ i := hm2 i
    _ ≤ ∑ j, τ j := Finset.single_le_sum (f := τ) (fun j _ => hτ j) (Finset.mem_univ i)

lemma bdd (τ : Fin n → ℝ) (hτ : 0 ≤ τ) :
    BddAbove ((fun m => ∑ A ∈ 𝒞.C, m A * v A) '' FuzzyGames.NTUCore.balances 𝒞 τ) := by
  refine ⟨∑ A ∈ 𝒞.C, (∑ j, τ j) * |v A|, ?_⟩
  rintro _ ⟨m, hm, rfl⟩
  apply Finset.sum_le_sum
  intro A hA
  have h1 := bal_le 𝒞 τ hτ m hm A hA
  have h0 := hm.1 A
  calc m A * v A ≤ m A * |v A| := mul_le_mul_of_nonneg_left (le_abs_self _) h0
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (abs_nonneg _)

lemma le_piV (τ : Fin n → ℝ) (hτ : 0 ≤ τ) (m : Finset (Fin n) → ℝ)
    (hm : m ∈ FuzzyGames.NTUCore.balances 𝒞 τ) :
    ∑ A ∈ 𝒞.C, m A * v A ≤ piV 𝒞 v τ :=
  le_csSup (bdd 𝒞 v τ hτ) ⟨m, hm, rfl⟩

lemma piV_le (τ : Fin n → ℝ) (hτ : 0 ≤ τ) (b : ℝ)
    (h : ∀ m ∈ FuzzyGames.NTUCore.balances 𝒞 τ, ∑ A ∈ 𝒞.C, m A * v A ≤ b) :
    piV 𝒞 v τ ≤ b :=
  csSup_le ((bal_nonempty 𝒞 τ hτ).image _) (by rintro _ ⟨m, hm, rfl⟩; exact h m hm)

lemma piV_add (τ σ : Fin n → ℝ) (hτ : 0 ≤ τ) (hσ : 0 ≤ σ) :
    piV 𝒞 v τ + piV 𝒞 v σ ≤ piV 𝒞 v (τ + σ) := by
  have hτσ : 0 ≤ τ + σ := add_nonneg hτ hσ
  have key : ∀ m ∈ FuzzyGames.NTUCore.balances 𝒞 τ, ∀ m' ∈ FuzzyGames.NTUCore.balances 𝒞 σ,
      ∑ A ∈ 𝒞.C, m A * v A + ∑ A ∈ 𝒞.C, m' A * v A ≤ piV 𝒞 v (τ + σ) := by
    intro m hm m' hm'
    have hmem : m + m' ∈ FuzzyGames.NTUCore.balances 𝒞 (τ + σ) := by
      refine ⟨fun A => ?_, fun A hA => ?_, fun i => ?_⟩
      · simpa using add_nonneg (hm.1 A) (hm'.1 A)
      · simp [hm.2.1 A hA, hm'.2.1 A hA]
      · simp [Finset.sum_add_distrib, hm.2.2 i, hm'.2.2 i]
    have h := le_piV 𝒞 v _ hτσ _ hmem
    simpa [add_mul, Finset.sum_add_distrib] using h
  have h1 : ∀ m ∈ FuzzyGames.NTUCore.balances 𝒞 τ,
      ∑ A ∈ 𝒞.C, m A * v A ≤ piV 𝒞 v (τ + σ) - piV 𝒞 v σ := by
    intro m hm
    have : piV 𝒞 v σ ≤ piV 𝒞 v (τ + σ) - ∑ A ∈ 𝒞.C, m A * v A :=
      piV_le 𝒞 v σ hσ _ (fun m' hm' => by linarith [key m hm m' hm'])
    linarith
  have := piV_le 𝒞 v τ hτ _ h1
  linarith

lemma piV_smul (t : ℝ) (ht : 0 ≤ t) (τ : Fin n → ℝ) (hτ : 0 ≤ τ) :
    t * piV 𝒞 v τ ≤ piV 𝒞 v (t • τ) := by
  rcases ht.eq_or_lt with h | h
  · subst h
    have hm : (0 : Finset (Fin n) → ℝ) ∈ FuzzyGames.NTUCore.balances 𝒞 (0 • τ) := by
      refine ⟨fun A => le_rfl, fun A _ => rfl, fun i => by simp⟩
    have := le_piV 𝒞 v _ (by simp) _ hm
    simpa using this
  · have hτ' : 0 ≤ t • τ := smul_nonneg ht hτ
    have key : ∀ m ∈ FuzzyGames.NTUCore.balances 𝒞 τ,
        t * ∑ A ∈ 𝒞.C, m A * v A ≤ piV 𝒞 v (t • τ) := by
      intro m hm
      have hmem : t • m ∈ FuzzyGames.NTUCore.balances 𝒞 (t • τ) := by
        refine ⟨fun A => ?_, fun A hA => ?_, fun i => ?_⟩
        · simpa using mul_nonneg ht (hm.1 A)
        · simp [hm.2.1 A hA]
        · simp [← Finset.mul_sum, hm.2.2 i]
      have h := le_piV 𝒞 v _ hτ' _ hmem
      simpa [mul_assoc, Finset.mul_sum] using h
    have := piV_le 𝒞 v τ hτ (piV 𝒞 v (t • τ) / t)
      (fun m hm => by rw [le_div_iff₀ h]; linarith [key m hm])
    rw [le_div_iff₀ h] at this
    linarith

end aux

lemma cube_nonneg {n : ℕ} (τ : Fin n → ℝ) (h : τ ∈ FuzzyGames.NTUCore.cube n) : 0 ≤ τ := h.1

lemma coal_univ_eq (n : ℕ) :
    FuzzyGames.NTUCore.coal (Finset.univ : Finset (Fin n)) = fun _ => (1 : ℝ) := by
  funext i; simp [FuzzyGames.NTUCore.coal]

/-- A supergradient. -/
lemma core_point {n : ℕ} (𝒞 : FuzzyGames.NTUCore.CoalFamily n) (v : Finset (Fin n) → ℝ) :
    ∃ c : Fin n → ℝ, ∑ i, c i = piV 𝒞 v (fun _ => 1) ∧
      ∀ τ : Fin n → ℝ, 0 ≤ τ → piV 𝒞 v τ ≤ ∑ i, τ i * c i := by
  set P := piV 𝒞 v with hP
  set O : Set (Fin n → ℝ) := Set.pi Set.univ (fun _ => Set.Ioi (0 : ℝ)) with hOdef
  have hO : IsOpen O := isOpen_set_pi Set.finite_univ (fun _ _ => isOpen_Ioi)
  have hOmem : ∀ σ, σ ∈ O ↔ ∀ i, 0 < σ i := by
    intro σ; simp [hOdef, Set.mem_pi]
  have hOconv : Convex ℝ O := by
    intro x hx y hy a b ha hb hab
    rw [hOmem] at *
    intro i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rcases ha.eq_or_lt with h | h
    · subst h
      have : b = 1 := by linarith
      subst this
      simpa using hy i
    · exact add_pos_of_pos_of_nonneg (mul_pos h (hx i)) (mul_nonneg hb (hy i).le)
  have hnn : ∀ σ ∈ O, 0 ≤ σ := fun σ hσ i => ((hOmem σ).1 hσ i).le
  have hconc : ConcaveOn ℝ O P := by
    refine ⟨hOconv, fun x hx y hy a b ha hb hab => ?_⟩
    have h1 := piV_smul 𝒞 v a ha x (hnn x hx)
    have h2 := piV_smul 𝒞 v b hb y (hnn y hy)
    have h3 := piV_add 𝒞 v (a • x) (b • y) (smul_nonneg ha (hnn x hx)) (smul_nonneg hb (hnn y hy))
    simp only [smul_eq_mul]
    linarith
  have hcont : ContinuousOn P O := hconc.continuousOn hO
  set S : Set ((Fin n → ℝ) × ℝ) := {p | p.1 ∈ O ∧ p.2 < P p.1} with hS
  have hSopen : IsOpen S := by
    have : S = {p : (Fin n → ℝ) × ℝ | p.1 ∈ O} ∩ (fun p : (Fin n → ℝ) × ℝ => P p.1 - p.2) ⁻¹' Set.Ioi 0 := by
      ext p; simp [hS, sub_pos]
    rw [this]
    refine ContinuousOn.isOpen_inter_preimage ?_ (hO.preimage continuous_fst) isOpen_Ioi
    exact (hcont.comp continuous_fst.continuousOn (fun p hp => hp)).sub continuous_snd.continuousOn
  have hSconv : Convex ℝ S := by
    intro p hp q hq a b ha hb hab
    refine ⟨?_, ?_⟩
    · exact hOconv hp.1 hq.1 ha hb hab
    · have hc := hconc.2 hp.1 hq.1 ha hb hab
      simp only [smul_eq_mul] at hc
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
      rcases ha.eq_or_lt with h | h
      · subst h
        have : b = 1 := by linarith
        subst this
        have := hq.2
        nlinarith
      · have h1 : a * p.2 < a * P p.1 := mul_lt_mul_of_pos_left hp.2 h
        have h2 : b * q.2 ≤ b * P q.1 := mul_le_mul_of_nonneg_left hq.2.le hb
        linarith
  have h1O : (fun _ : Fin n => (1 : ℝ)) ∈ O := (hOmem _).2 (fun _ => one_pos)
  have hp0 : ((fun _ : Fin n => (1 : ℝ)), P (fun _ => 1)) ∉ S := fun h => lt_irrefl _ h.2
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hSconv hSopen hp0
  set a : Fin n → ℝ := fun i => f (Pi.single i 1, 0) with ha
  set b : ℝ := f (0, 1) with hb
  have hdec : ∀ (σ : Fin n → ℝ) (t : ℝ), f (σ, t) = ∑ i, σ i * a i + t * b := by
    intro σ t
    have e : (σ, t) = ∑ i, σ i • ((Pi.single i (1 : ℝ) : Fin n → ℝ), (0 : ℝ)) + t • ((0 : Fin n → ℝ), (1 : ℝ)) := by
      ext j <;> simp [Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, Pi.single_apply]
    rw [e]
    simp only [map_add, map_sum, map_smul, smul_eq_mul]
    rfl
  have hf' : ∀ σ ∈ O, ∀ t, t < P σ →
      ∑ i, σ i * a i + t * b < ∑ i, (1 : ℝ) * a i + P (fun _ => 1) * b := by
    intro σ hσ t ht
    have := hf (σ, t) ⟨hσ, ht⟩
    rw [hdec, hdec] at this
    exact this
  set A : (Fin n → ℝ) → ℝ := fun σ => ∑ i, σ i * a i with hA
  have hA1 : ∀ (s : ℝ) σ, A (s • σ) = s * A σ := by
    intro s σ
    simp [hA, Finset.mul_sum, mul_assoc]
  have hbpos : 0 < b := by
    have := hf' _ h1O (P (fun _ => 1) - 1) (by linarith)
    nlinarith
  set K : ℝ := A (fun _ => 1) + b * P (fun _ => 1) with hK
  have h2 : ∀ σ ∈ O, A σ + P σ * b ≤ K := by
    intro σ hσ
    by_contra hcon
    push Not at hcon
    set g := A σ + P σ * b - K with hg
    have hgpos : 0 < g := by linarith
    have hgb : 0 < g / (2 * b) := by positivity
    have hbt := hf' σ hσ (P σ - g / (2 * b)) (by linarith)
    have e : g / (2 * b) * b = g / 2 := by field_simp
    have : (P σ - g / (2 * b)) * b = P σ * b - g / 2 := by rw [sub_mul, e]
    have hA' : ∑ i, σ i * a i = A σ := rfl
    have hA1' : ∑ i, (1 : ℝ) * a i = A (fun _ => 1) := rfl
    rw [hA', hA1', this] at hbt
    linarith
  have h3 : ∀ σ ∈ O, ∀ s : ℝ, 0 < s → s * (A σ + P σ * b) ≤ K := by
    intro σ hσ s hs
    have hsO : s • σ ∈ O := by
      rw [hOmem] at *
      intro i; simpa using mul_pos hs (hσ i)
    have h := h2 _ hsO
    have h4 := piV_smul 𝒞 v s hs.le σ (hnn σ hσ)
    rw [hA1] at h
    have h5 := mul_le_mul_of_nonneg_right h4 hbpos.le
    nlinarith
  have hX : ∀ σ ∈ O, A σ + P σ * b ≤ 0 := by
    intro σ hσ
    by_contra hcon
    push Not at hcon
    have := h3 σ hσ ((|K| + 1) / (A σ + P σ * b)) (by positivity)
    rw [div_mul_cancel₀ _ hcon.ne'] at this
    linarith [le_abs_self K]
  have hK0 : K = 0 := by
    have hk1 : K ≤ 0 := by
      have := hX _ h1O
      simpa [hK, mul_comm] using this
    have := h3 _ h1O (1 / 2) (by norm_num)
    have e : A (fun _ => 1) + P (fun _ => 1) * b = K := by rw [hK]; ring
    rw [e] at this
    linarith
  refine ⟨fun i => -(a i / b), ?_, ?_⟩
  · have e : ∑ i, -(a i / b) = -(A (fun _ => 1)) / b := by
      simp only [hA, one_mul]
      rw [neg_div, Finset.sum_div, Finset.sum_neg_distrib]
    rw [e, div_eq_iff hbpos.ne']
    linarith
  · intro τ hτ
    have e : ∑ i, τ i * -(a i / b) = -(A τ) / b := by
      simp only [hA]
      rw [neg_div, Finset.sum_div, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      ring
    rw [e, le_div_iff₀ hbpos]
    have h1pos : (fun i => τ i + 1) ∈ O := (hOmem _).2 (fun i => by have h := hτ i; simp only [Pi.zero_apply] at h; linarith)
    have hsum : (fun i => τ i + 1) = τ + (fun _ => 1) := by funext i; simp
    have hadd := piV_add 𝒞 v τ (fun _ => 1) hτ (fun _ => zero_le_one)
    have hx := hX _ h1pos
    rw [hsum] at hx
    have hAadd : A (τ + fun _ => 1) = A τ + A (fun _ => 1) := by
      simp [hA, add_mul, Finset.sum_add_distrib]
    rw [hAadd] at hx
    have hx1 : A (fun _ => 1) + P (fun _ => 1) * b = 0 := by rw [← hK0, hK]; ring
    nlinarith [mul_le_mul_of_nonneg_right hadd hbpos.le]

lemma main {n : ℕ} (𝒞 : FuzzyGames.NTUCore.CoalFamily n) (v : Finset (Fin n) → ℝ) :
    (fuzzyCore (piV 𝒞 v)).Nonempty ∧ Convex ℝ (fuzzyCore (piV 𝒞 v)) ∧
      IsCompact (fuzzyCore (piV 𝒞 v)) := by
  have hcore : ∀ c, c ∈ fuzzyCore (piV 𝒞 v) ↔ (∑ i, c i = piV 𝒞 v (fun _ => 1) ∧
      ∀ τ ∈ FuzzyGames.NTUCore.cube n, ∑ i, τ i * c i ≥ piV 𝒞 v τ) := by
    intro c; simp only [fuzzyCore, coal_univ_eq, Set.mem_setOf_eq]
  refine ⟨?_, ?_, ?_⟩
  · obtain ⟨c, h1, h2⟩ := core_point 𝒞 v
    exact ⟨c, (hcore c).2 ⟨h1, fun τ hτ => h2 τ (cube_nonneg τ hτ)⟩⟩
  · intro x hx y hy a b ha hb hab
    rw [hcore] at *
    refine ⟨?_, fun τ hτ => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hx.1, hy.1]
      rw [← add_mul, hab, one_mul]
    · have h1 := hx.2 τ hτ
      have h2 := hy.2 τ hτ
      have : ∑ i, τ i * (a • x + b • y) i = a * ∑ i, τ i * x i + b * ∑ i, τ i * y i := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this]
      have := mul_le_mul_of_nonneg_left h1 ha
      have := mul_le_mul_of_nonneg_left h2 hb
      nlinarith [mul_le_mul_of_nonneg_left h1 ha, mul_le_mul_of_nonneg_left h2 hb,
        (by rw [← add_mul, hab, one_mul] : piV 𝒞 v τ = a * piV 𝒞 v τ + b * piV 𝒞 v τ)]
  · have hclosed : IsClosed (fuzzyCore (piV 𝒞 v)) := by
      have : fuzzyCore (piV 𝒞 v) = {c | ∑ i, c i = piV 𝒞 v (fun _ => 1)} ∩
          ⋂ τ ∈ FuzzyGames.NTUCore.cube n, {c | piV 𝒞 v τ ≤ ∑ i, τ i * c i} := by
        ext c; rw [hcore]; simp [Set.mem_iInter, ge_iff_le]
      rw [this]
      refine IsClosed.inter (isClosed_eq (continuous_finset_sum _ (fun i _ => continuous_apply i))
        continuous_const) (isClosed_biInter (fun τ _ => ?_))
      exact isClosed_le continuous_const
        (continuous_finset_sum _ (fun i _ => continuous_const.mul (continuous_apply i)))
    set L : Fin n → ℝ := fun i => piV 𝒞 v (Pi.single i 1) with hL
    set U : Fin n → ℝ := fun i => piV 𝒞 v (fun _ => 1) - ∑ j ∈ Finset.univ.erase i, L j with hU
    have hsub : fuzzyCore (piV 𝒞 v) ⊆ Set.Icc L U := by
      intro c hc
      rw [hcore] at hc
      have hlow : ∀ i, L i ≤ c i := by
        intro i
        have hcube : (Pi.single i (1 : ℝ) : Fin n → ℝ) ∈ FuzzyGames.NTUCore.cube n := by
          constructor
          · intro j; by_cases h : j = i <;> simp [Pi.single_apply, h]
          · intro j; by_cases h : j = i <;> simp [Pi.single_apply, h]
        have := hc.2 _ hcube
        simpa [Pi.single_apply] using this
      refine ⟨hlow, fun i => ?_⟩
      have hs := hc.1
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at hs
      have : ∑ j ∈ Finset.univ.erase i, L j ≤ ∑ j ∈ Finset.univ.erase i, c j :=
        Finset.sum_le_sum (fun j _ => hlow j)
      simp only [hU]
      linarith
    exact (isCompact_Icc).of_isClosed_subset hclosed hsub

end FuzzyGames.TUCore

theorem solution {n : ℕ} (𝒞 : FuzzyGames.NTUCore.CoalFamily n) (v : Finset (Fin n) → ℝ) :
    (FuzzyGames.TUCore.fuzzyCore (FuzzyGames.TUCore.piV 𝒞 v)).Nonempty ∧
      Convex ℝ (FuzzyGames.TUCore.fuzzyCore (FuzzyGames.TUCore.piV 𝒞 v)) ∧
      IsCompact (FuzzyGames.TUCore.fuzzyCore (FuzzyGames.TUCore.piV 𝒞 v)) :=
  FuzzyGames.TUCore.main 𝒞 v
