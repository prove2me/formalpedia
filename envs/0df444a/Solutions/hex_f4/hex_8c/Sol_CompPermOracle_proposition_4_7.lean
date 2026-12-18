-- Prove2me | solution 1 for CompPermOracle.proposition_4_7
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T08:33:33.252203+00:00
-- url     : https://prove2.me/submissions/619c175e-6cdb-406b-aabd-c262ac4f60e3
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_b7.hex_03.Thm_CompPermOracle_lemma_4_10
import Theorems.hex_bc.hex_ea.Thm_CompPermOracle_lemma_4_11
import Theorems.hex_4a.hex_3a.Thm_CompPermOracle_lemma_4_13
import Theorems.hex_e0.hex_65.Thm_CompPermOracle_lemma_4_15
import Theorems.hex_73.hex_d8.Thm_CompPermOracle_lemma_4_16

open CompPermOracle

set_option autoImplicit false

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace W31P

lemma ket_apply {X : Type} [DecidableEq X] (x y : X) :
    (ket x : Hil X) y = if y = x then 1 else 0 := by
  unfold ket; rw [PiLp.single_apply]

lemma ketBra_apply {X Y : Type} [Fintype X] [Fintype Y] (u : Hil Y) (v w : Hil X) :
    ketBra u v w = inner ℂ v w • u := by
  unfold ketBra
  rw [ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]

lemma inner_ket_left {X : Type} [Fintype X] [DecidableEq X] (x : X) (w : Hil X) :
    inner ℂ (ket x) w = w x := by
  unfold ket; rw [EuclideanSpace.inner_single_left]; simp

lemma ketTensor_apply {A X : Type} (u : Hil A) (v : Hil X) (p : A × X) :
    ketTensor u v p = u p.1 * v p.2 := rfl

lemma sum_apply' {X : Type} {I : Type} (s : Finset I) (f : I → Hil X) (x : X) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]

lemma expand {X : Type} [Fintype X] [DecidableEq X] (v : Hil X) :
    v = ∑ x, v x • ket x := by
  ext y
  rw [sum_apply']
  simp only [PiLp.smul_apply, ket_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq]
  simp

lemma clm_apply_eq_sum {X Y : Type} [Fintype X] [DecidableEq X]
    (S : Hil X →L[ℂ] Hil Y) (v : Hil X) : S v = ∑ x, v x • S (ket x) := by
  conv_lhs => rw [expand v]
  rw [map_sum]
  simp only [map_smul]

lemma opTensor_apply {A B X Y : Type} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    [DecidableEq A] [DecidableEq X] (S : Hil A →L[ℂ] Hil B) (T : Hil X →L[ℂ] Hil Y)
    (Φ : Hil (A × X)) (b : B) (y : Y) :
    opTensor S T Φ (b, y) = ∑ p : A × X, Φ p * (S (ket p.1) b * T (ket p.2) y) := by
  unfold opTensor
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [ketBra_apply, inner_ket_left, PiLp.smul_apply, ketTensor_apply, smul_eq_mul]

/-- Slice along the first register: `(sliceL Φ r) a = Φ (a, r)`. -/
noncomputable def sliceL {C R : Type} (Φ : Hil (C × R)) (r : R) : Hil C :=
  WithLp.toLp 2 fun a => Φ (a, r)

lemma opTensor_one_right_apply {A B X : Type} [Fintype A] [Fintype B] [Fintype X]
    [DecidableEq A] [DecidableEq X] (S : Hil A →L[ℂ] Hil B) (Φ : Hil (A × X)) (b : B) (y : X) :
    opTensor S (1 : Hil X →L[ℂ] Hil X) Φ (b, y) = S (sliceL Φ y) b := by
  rw [opTensor_apply, clm_apply_eq_sum S (sliceL Φ y), sum_apply', Fintype.sum_prod_type]
  simp only [ContinuousLinearMap.one_apply, ket_apply]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single y]
  · simp [sliceL]
  · intro x _ hx; simp [Ne.symm hx]
  · simp

lemma norm_sq_eq_sum {X : Type} [Fintype X] (v : Hil X) : ‖v‖ ^ 2 = ∑ x, ‖v x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]

lemma norm_sq_prod' {C R : Type} [Fintype C] [Fintype R] (Φ : Hil (C × R)) :
    ‖Φ‖ ^ 2 = ∑ r, ‖sliceL Φ r‖ ^ 2 := by
  rw [norm_sq_eq_sum, Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun r _ => ?_)
  rw [norm_sq_eq_sum]
  rfl

end W31P

namespace W31P
lemma sqrt_eq_of_sq {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a ^ 2 = b ^ 2) : a = b := by
  nlinarith [sq_nonneg (a - b), sq_nonneg (a + b)]


lemma norm_ket {X : Type} [DecidableEq X] [Fintype X] (x : X) : ‖(ket x : Hil X)‖ = 1 := by
  unfold ket; rw [EuclideanSpace.norm_single]; simp
end W31P

namespace W31P

variable {N : ℕ}

lemma norm_sq_sum_orth {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type}
    (s : Finset ι) (a : ι → E) (h : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → inner ℂ (a i) (a j) = 0) :
    ‖∑ i ∈ s, a i‖ ^ 2 = ∑ i ∈ s, ‖a i‖ ^ 2 := by
  have h1 : inner ℂ (∑ i ∈ s, a i) (∑ i ∈ s, a i) = ∑ i ∈ s, inner ℂ (a i) (a i) := by
    rw [sum_inner]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [inner_sum, Finset.sum_eq_single i]
    · intro j hj hji; exact h i hi j hj (Ne.symm hji)
    · intro hi'; exact absurd hi hi'
  have h2 := congrArg Complex.re h1
  rw [inner_self_eq_norm_sq_to_K, Complex.re_sum] at h2
  simp only [inner_self_eq_norm_sq_to_K] at h2
  exact_mod_cast h2

lemma Hle_mono (r : ℕ) : Hle N r ≤ Hle N (r + 1) := by
  unfold Hle
  apply Submodule.span_mono
  rintro v ⟨f, hf, rfl⟩
  exact ⟨f, by omega, rfl⟩

lemma Hle_mono' {r s : ℕ} (h : r ≤ s) : Hle N r ≤ Hle N s := by
  induction s with
  | zero => have : r = 0 := by omega
            subst this; exact le_rfl
  | succ s ih =>
    rcases Nat.lt_or_ge r (s + 1) with h' | h'
    · exact le_trans (ih (by omega)) (Hle_mono s)
    · have : r = s + 1 := by omega
      subst this; exact le_rfl

lemma Hlevel_le_Hle (r : ℕ) : Hlevel N r ≤ Hle N r := by
  cases r with
  | zero => exact le_rfl
  | succ r => exact inf_le_left

/-- `Π_{≤ r+1} = Π_{≤ r} + Π_{r+1}`. -/
lemma ProjLe_succ (r : ℕ) : ProjLe N (r + 1) = ProjLe N r + ProjLevel N (r + 1) := by
  ext1 v
  rw [ContinuousLinearMap.add_apply]
  unfold ProjLe ProjLevel Hlevel
  have hK : (Hle N r).starProjection v ∈ Hle N (r + 1) :=
    Hle_mono r (Submodule.starProjection_apply_mem _ _)
  have key : (Hle N (r + 1) ⊓ (Hle N r)ᗮ).starProjection v =
      (Hle N (r + 1)).starProjection v - (Hle N r).starProjection v := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    · refine ⟨Submodule.sub_mem _ (Submodule.starProjection_apply_mem _ _) hK, ?_⟩
      show _ ∈ (Hle N r)ᗮ
      rw [Submodule.mem_orthogonal]
      intro k hk
      rw [inner_sub_right, ← Submodule.inner_starProjection_left_eq_right,
        ← Submodule.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.mpr (Hle_mono r hk),
        Submodule.starProjection_eq_self_iff.mpr hk, sub_self]
    · intro w hw
      rw [inner_eq_zero_symm]
      obtain ⟨hw1, hw2⟩ := hw
      have e1 : inner ℂ w (v - (Hle N (r + 1)).starProjection v) = 0 := by
        rw [inner_sub_right, ← Submodule.inner_starProjection_left_eq_right,
          Submodule.starProjection_eq_self_iff.mpr hw1, sub_self]
      have e2 : inner ℂ w ((Hle N r).starProjection v) = 0 :=
        (Submodule.mem_orthogonal' _ _).mp hw2 _ (Submodule.starProjection_apply_mem _ _)
      have : v - ((Hle N (r + 1)).starProjection v - (Hle N r).starProjection v) =
          (v - (Hle N (r + 1)).starProjection v) + (Hle N r).starProjection v := by abel
      rw [this, inner_add_right, e1, e2, add_zero]
  rw [key]
  abel

lemma ProjLe_eq_sum (t : ℕ) : ProjLe N t = ∑ s ∈ Finset.range (t + 1), ProjLevel N s := by
  induction t with
  | zero => simp [ProjLe, ProjLevel, Hlevel]
  | succ t ih => rw [ProjLe_succ, ih, Finset.sum_range_succ _ (t + 1)]

end W31P

namespace W31P

variable {N : ℕ}

/-- The restriction of a permutation to all points except `x₀`. -/
def dropOne (φ : Equiv.Perm (Fin N)) (x₀ : Fin N) : PartialPerm N where
  toFun x := if x = x₀ then none else some (φ x)
  invFun y := if y = φ x₀ then none else some (φ.symm y)
  inv := by
    intro x y
    by_cases hx : x = x₀
    · subst hx
      simp only [if_true, reduceCtorEq, iff_false]
      split_ifs with hy
      · simp
      · intro h
        apply hy
        have := Option.some_injective _ h
        rw [← this]; simp
    · simp only [hx, if_false, Option.some.injEq]
      split_ifs with hy
      · simp only [reduceCtorEq, false_iff]
        intro h
        apply hx
        exact φ.injective (h.trans hy)
      · constructor
        · intro h
          have h' := Option.some_injective _ h
          rw [← h']; simp
        · intro h; rw [← h]; simp

lemma dropOne_apply (φ : Equiv.Perm (Fin N)) (x₀ x : Fin N) :
    dropOne φ x₀ x = if x = x₀ then none else some (φ x) := rfl

lemma size_dropOne (φ : Equiv.Perm (Fin N)) (x₀ : Fin N) : size (dropOne φ x₀) = N - 1 := by
  unfold size
  have : (Finset.univ.filter fun x => ¬ NotInDom (dropOne φ x₀) x) = Finset.univ.erase x₀ := by
    ext x
    rw [Finset.mem_filter, Finset.mem_erase]
    unfold NotInDom
    rw [dropOne_apply]
    by_cases h : x = x₀ <;> simp [h]
  rw [this, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]

lemma completion_dropOne (φ : Equiv.Perm (Fin N)) (x₀ : Fin N) :
    completion (dropOne φ x₀) = ket φ := by
  unfold completion
  have hset : (Finset.univ.filter fun ψ : Equiv.Perm (Fin N) =>
      ∀ x y, dropOne φ x₀ x = some y → ψ x = y) = {φ} := by
    ext ψ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have hne : ∀ x, x ≠ x₀ → ψ x = φ x := by
        intro x hx; apply h x; rw [dropOne_apply, if_neg hx]
      ext1 x
      by_cases hx : x = x₀
      · subst hx
        obtain ⟨w, hw⟩ := φ.surjective (ψ x)
        by_cases hwx : w = x
        · rw [← hw, hwx]
        · have := hne w hwx
          rw [hw] at this
          exact absurd (ψ.injective this) hwx
      · exact hne x hx
    · rintro rfl x y hxy
      rw [dropOne_apply] at hxy
      split_ifs at hxy
      exact Option.some_injective _ hxy
  rw [hset, Finset.sum_singleton, size_dropOne]
  have hN : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr (fun h => by subst h; exact Fin.elim0 x₀)
  have : N - (N - 1) = 1 := by omega
  rw [this]
  simp

lemma Hle_top (hN : 1 ≤ N) : Hle N (N - 1) = ⊤ := by
  rw [eq_top_iff]
  rintro v -
  rw [expand v]
  refine Submodule.sum_mem _ (fun φ _ => Submodule.smul_mem _ _ ?_)
  have x₀ : Fin N := ⟨0, by omega⟩
  rw [← completion_dropOne φ x₀]
  exact Submodule.subset_span ⟨dropOne φ x₀, by rw [size_dropOne], rfl⟩

lemma ProjLe_top (hN : 1 ≤ N) : ProjLe N (N - 1) = 1 := by
  ext1 v
  unfold ProjLe
  rw [ContinuousLinearMap.one_apply, Submodule.starProjection_eq_self_iff, Hle_top hN]
  trivial

lemma sum_ProjLevel (hN : 1 ≤ N) : ∑ s ∈ Finset.range N, ProjLevel N s = 1 := by
  have h := ProjLe_eq_sum (N := N) (N - 1)
  rw [ProjLe_top hN, show N - 1 + 1 = N by omega] at h
  exact h.symm

lemma Hlevel_bot {r : ℕ} (hr : N ≤ r) (hN : 1 ≤ N) : Hlevel N r = ⊥ := by
  obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
  show Hle N (r' + 1) ⊓ (Hle N r')ᗮ = ⊥
  have : Hle N r' = ⊤ := by
    rw [eq_top_iff, ← Hle_top hN]; exact Hle_mono' (by omega)
  rw [this, Submodule.top_orthogonal_eq_bot, inf_bot_eq]

end W31P

namespace W31P

variable {N : ℕ}

lemma level_orth {r s : ℕ} (h : r < s) {ψ φ : Hil (Equiv.Perm (Fin N))} (hψ : ψ ∈ Hlevel N r)
    (hφ : φ ∈ Hlevel N s) : inner ℂ ψ φ = 0 := by
  obtain ⟨s', rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have hφ' : φ ∈ (Hle N s')ᗮ := hφ.2
  have hψ' : ψ ∈ Hle N s' := Hle_mono' (by omega) (Hlevel_le_Hle r hψ)
  rw [inner_eq_zero_symm]
  exact (Submodule.mem_orthogonal' _ _).mp hφ' ψ hψ'

lemma level_orth' {r s : ℕ} (h : r ≠ s) {ψ φ : Hil (Equiv.Perm (Fin N))} (hψ : ψ ∈ Hlevel N r)
    (hφ : φ ∈ Hlevel N s) : inner ℂ ψ φ = 0 := by
  rcases Nat.lt_or_gt_of_ne h with h' | h'
  · exact level_orth h' hψ hφ
  · rw [inner_eq_zero_symm]; exact level_orth h' hφ hψ

lemma ProjLevel_mem (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) : ProjLevel N r v ∈ Hlevel N r :=
  Submodule.starProjection_apply_mem _ _

lemma ProjLevel_idem (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    ProjLevel N r (ProjLevel N r v) = ProjLevel N r v := by
  unfold ProjLevel
  rw [Submodule.starProjection_eq_self_iff]
  exact Submodule.starProjection_apply_mem _ _

lemma ProjLevel_of_mem {r : ℕ} {v : Hil (Equiv.Perm (Fin N))} (hv : v ∈ Hlevel N r) :
    ProjLevel N r v = v := by
  unfold ProjLevel; rw [Submodule.starProjection_eq_self_iff]; exact hv

lemma ProjLevel_of_mem_ne {r s : ℕ} (h : r ≠ s) {v : Hil (Equiv.Perm (Fin N))}
    (hv : v ∈ Hlevel N r) : ProjLevel N s v = 0 := by
  unfold ProjLevel
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
  intro u hu
  rw [sub_zero]
  exact level_orth' h hv hu

lemma Lsub_coord {r : ℕ} {a : Hil (PartialPerm N)} (ha : a ∈ Lsub N r) (g : PartialPerm N)
    (hg : size g ≠ r) : a g = 0 := by
  unfold Lsub at ha
  induction ha using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨f, hf, rfl⟩ := hv
    rw [ket_apply, if_neg]
    intro h; subst h; exact hg hf
  | zero => simp
  | add x y _ _ hx hy => rw [PiLp.add_apply, hx, hy, add_zero]
  | smul c x _ hx => rw [PiLp.smul_apply, hx, smul_zero]

lemma Lsub_orth {r s : ℕ} (h : r ≠ s) {a b : Hil (PartialPerm N)} (ha : a ∈ Lsub N r)
    (hb : b ∈ Lsub N s) : inner ℂ a b = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero (fun g _ => ?_)
  by_cases hg : size g = r
  · rw [Lsub_coord hb g (by omega)]; simp
  · rw [Lsub_coord ha g hg]; simp

lemma synth_ket (r : ℕ) (g : PartialPerm N) :
    synth N r (ket g) = if size g = r then completion g else 0 := by
  unfold synth
  rw [ContinuousLinearMap.sum_apply]
  simp only [ketBra_apply, inner_ket_left, ket_apply]
  by_cases hg : size g = r
  · rw [if_pos hg, Finset.sum_eq_single g]
    · simp
    · intro f _ hf; simp [hf]
    · intro hg'; simp [levelSet, hg] at hg'
  · rw [if_neg hg, Finset.sum_eq_zero]
    intro f hf
    have hf' : size f = r := by simpa [levelSet] using hf
    have : g ≠ f := by intro h; subst h; exact hg hf'
    simp [this, Ne.symm this]

lemma adjSynth_mem (r : ℕ) (w : Hil (Equiv.Perm (Fin N))) :
    ContinuousLinearMap.adjoint (synth N r) w ∈ Lsub N r := by
  set u := ContinuousLinearMap.adjoint (synth N r) w
  rw [expand u]
  refine Submodule.sum_mem _ (fun g _ => ?_)
  by_cases hg : size g = r
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨g, hg, rfl⟩)
  · have : u g = 0 := by
      rw [← inner_ket_left, ContinuousLinearMap.adjoint_inner_right, synth_ket, if_neg hg,
        inner_zero_left]
    rw [this, zero_smul]
    exact Submodule.zero_mem _

lemma adjGam_mem (r : ℕ) (w : Hil (Equiv.Perm (Fin N))) :
    ContinuousLinearMap.adjoint (Gam N r) w ∈ Lsub N r := by
  unfold Gam
  rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.comp_apply]
  exact adjSynth_mem r _

lemma Vtr_mem (r : ℕ) (w : Hil (Equiv.Perm (Fin N))) : Vtr N r w ∈ Lsub N r := by
  unfold Vtr; rw [ContinuousLinearMap.comp_apply]; exact adjGam_mem r _

lemma Vr_mem (r : ℕ) (w : Hil (Equiv.Perm (Fin N))) : Vr N r w ∈ Lsub N r := by
  unfold Vr; rw [ContinuousLinearMap.comp_apply]; exact adjGam_mem r _

lemma Vtmap_apply (ψ : Hil (Equiv.Perm (Fin N))) :
    Vtmap N ψ = ∑ r ∈ Finset.range N, Vtr N r (ProjLevel N r ψ) := by
  unfold Vtmap; rw [ContinuousLinearMap.sum_apply]; rfl

lemma Vmap_apply (ψ : Hil (Equiv.Perm (Fin N))) :
    Vmap N ψ = ∑ r ∈ Finset.range N, Vr N r (ProjLevel N r ψ) := by
  unfold Vmap; rw [ContinuousLinearMap.sum_apply]; rfl

lemma norm_sq_levels (hN : 1 ≤ N) (ψ : Hil (Equiv.Perm (Fin N))) :
    ∑ r ∈ Finset.range N, ‖ProjLevel N r ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have h1 : ψ = ∑ r ∈ Finset.range N, ProjLevel N r ψ := by
    rw [← ContinuousLinearMap.sum_apply, sum_ProjLevel hN]; rfl
  conv_rhs => rw [h1]
  rw [norm_sq_sum_orth]
  intro i _ j _ hij
  exact level_orth' hij (ProjLevel_mem i ψ) (ProjLevel_mem j ψ)

lemma norm_Vtr_level (r : ℕ) (v : Hil (Equiv.Perm (Fin N))) :
    ‖Vtr N r (ProjLevel N r v)‖ = ‖ProjLevel N r v‖ := by
  have hD := (lemma_4_10 (N := N) (r := r)).2.2.2.1
  have h : inner ℂ (Vtr N r (ProjLevel N r v)) (Vtr N r (ProjLevel N r v)) =
      inner ℂ (ProjLevel N r v) (ProjLevel N r v) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.comp_apply, hD,
      ProjLevel_idem]
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  exact_mod_cast h

lemma Vtmap_isometry (hN : 1 ≤ N) (ψ : Hil (Equiv.Perm (Fin N))) : ‖Vtmap N ψ‖ = ‖ψ‖ := by
  apply sqrt_eq_of_sq (norm_nonneg _) (norm_nonneg _)
  rw [Vtmap_apply, norm_sq_sum_orth, ← norm_sq_levels hN ψ]
  · refine Finset.sum_congr rfl (fun r _ => ?_)
    rw [norm_Vtr_level]
  · intro i _ j _ hij
    exact Lsub_orth hij (Vtr_mem i _) (Vtr_mem j _)

lemma Vtmap_level (hN : 1 ≤ N) (r : ℕ) (ψ : Hil (Equiv.Perm (Fin N))) (hψ : ψ ∈ Hlevel N r) :
    Vtmap N ψ ∈ Lsub N r := by
  by_cases hr : r < N
  · rw [Vtmap_apply, Finset.sum_eq_single r]
    · rw [ProjLevel_of_mem hψ]; exact Vtr_mem r ψ
    · intro s _ hs; rw [ProjLevel_of_mem_ne (Ne.symm hs) hψ, map_zero]
    · intro hr'; exact absurd (Finset.mem_range.mpr hr) hr'
  · rw [Hlevel_bot (by omega) hN] at hψ
    rw [(Submodule.mem_bot ℂ).mp hψ, map_zero]
    exact Submodule.zero_mem _

end W31P

namespace W31P

open scoped ComplexOrder

variable {N : ℕ}

lemma size_eq_zero_iff (f : PartialPerm N) : size f = 0 ↔ f = ⊥ := by
  constructor
  · intro h
    unfold size at h
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h
    ext1 x
    have := h (Finset.mem_univ x)
    unfold NotInDom at this
    push Not at this
    rw [this]; rfl
  · rintro rfl
    unfold size
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _
    unfold NotInDom
    simp

lemma completion_bot : completion (⊥ : PartialPerm N) = uniformPerm N := by
  unfold completion uniformPerm
  rw [(size_eq_zero_iff (⊥ : PartialPerm N)).mpr rfl, Nat.sub_zero]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext φ
  simp

lemma uniformPerm_mem : uniformPerm N ∈ Hlevel N 0 := by
  rw [← completion_bot]
  exact Submodule.subset_span ⟨⊥, by rw [(size_eq_zero_iff _).mpr rfl], rfl⟩

lemma norm_uniformPerm : ‖uniformPerm N‖ = 1 := by
  apply sqrt_eq_of_sq (norm_nonneg _) zero_le_one
  unfold uniformPerm
  rw [norm_smul, mul_pow, norm_sq_eq_sum]
  have h1 : ∀ φ : Equiv.Perm (Fin N), ‖(∑ ψ : Equiv.Perm (Fin N), (ket ψ : Hil (Equiv.Perm (Fin N)))) φ‖ ^ 2 = 1 := by
    intro φ
    rw [sum_apply']
    simp only [ket_apply]
    rw [Finset.sum_ite_eq]
    simp
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    nsmul_eq_mul, mul_one]
  have hf : (0 : ℝ) < (N.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos N
  rw [norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), inv_pow,
    Real.sq_sqrt hf.le, one_pow, inv_mul_cancel₀ hf.ne']

lemma Lsub_zero_eq {a : Hil (PartialPerm N)} (ha : a ∈ Lsub N 0) : a = a ⊥ • ket ⊥ := by
  conv_lhs => rw [expand a]
  rw [Finset.sum_eq_single ⊥]
  · intro g _ hg
    rw [Lsub_coord ha g (fun h => hg ((size_eq_zero_iff g).mp h)), zero_smul]
  · simp

lemma Vtmap_uniform (hN : 1 ≤ N) : Vtmap N (uniformPerm N) = ket ⊥ := by
  set S := uniformPerm N
  have hS : S ∈ Hlevel N 0 := uniformPerm_mem
  have hV : Vtmap N S = Vtr N 0 S := by
    rw [Vtmap_apply, Finset.sum_eq_single 0]
    · rw [ProjLevel_of_mem hS]
    · intro s _ hs; rw [ProjLevel_of_mem_ne (Ne.symm hs) hS, map_zero]
    · intro h0; exact absurd (Finset.mem_range.mpr (by omega)) h0
  have hmem := Vtmap_level hN 0 S hS
  have heq := Lsub_zero_eq hmem
  set c := Vtmap N S ⊥ with hc
  -- the coefficient is a nonnegative real
  have hGam : Gam N 0 (ket ⊥) = S := by
    unfold Gam
    rw [ContinuousLinearMap.comp_apply, synth_ket, if_pos ((size_eq_zero_iff _).mpr rfl),
      completion_bot, ProjLevel_of_mem hS]
  have hcval : c = inner ℂ S (GramInvSqrt N 0 S) := by
    rw [hc, hV, ← inner_ket_left]
    unfold Vtr
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, hGam]
  have hpos : (GramInvSqrt N 0).IsPositive := by
    rw [← ContinuousLinearMap.nonneg_iff_isPositive]
    unfold GramInvSqrt
    exact cfc_nonneg (fun x _ => inv_nonneg.mpr (Real.sqrt_nonneg x))
  have hc0 : 0 ≤ c := by rw [hcval]; exact hpos.inner_nonneg_right S
  have hnorm : ‖c‖ = 1 := by
    have h1 : ‖Vtmap N S‖ = 1 := by rw [Vtmap_isometry hN, norm_uniformPerm]
    rw [heq, norm_smul, norm_ket, mul_one] at h1
    exact h1
  have hc1 : c = 1 := by
    rw [Complex.nonneg_iff] at hc0
    obtain ⟨hre, him⟩ := hc0
    have hcre : c = (c.re : ℂ) := Complex.ext rfl (by simp [← him])
    rw [hcre] at hnorm ⊢
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre] at hnorm
    rw [hnorm, Complex.ofReal_one]
  rw [heq, hc1, one_smul]

end W31P

namespace W31P

section ColRow

variable {I X Z : Type} [Fintype I] [Fintype X] [Fintype Z]

lemma col_sq_eq (T : I → Hil X →L[ℂ] Hil Z) :
    Col T ^ 2 = ‖∑ y, (ContinuousLinearMap.adjoint (T y)).comp (T y)‖ := by
  unfold Col; rw [Real.sq_sqrt (norm_nonneg _)]

lemma row_sq_eq (T : I → Hil X →L[ℂ] Hil Z) :
    Row T ^ 2 = ‖∑ y, (T y).comp (ContinuousLinearMap.adjoint (T y))‖ := by
  unfold Row; rw [Real.sq_sqrt (norm_nonneg _)]

lemma re_inner_self_eq {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (v : E) :
    (inner ℂ v v).re = ‖v‖ ^ 2 := by
  rw [inner_self_eq_norm_sq_to_K]; norm_cast

lemma sum_norm_sq_eq_col (T : I → Hil X →L[ℂ] Hil Z) (ψ : Hil X) :
    ∑ y, ‖T y ψ‖ ^ 2 =
      (inner ℂ ψ ((∑ y, (ContinuousLinearMap.adjoint (T y)).comp (T y)) ψ)).re := by
  rw [ContinuousLinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right, re_inner_self_eq]

lemma sum_norm_sq_eq_row (T : I → Hil X →L[ℂ] Hil Z) (w : Hil Z) :
    ∑ y, ‖ContinuousLinearMap.adjoint (T y) w‖ ^ 2 =
      (inner ℂ w ((∑ y, (T y).comp (ContinuousLinearMap.adjoint (T y))) w)).re := by
  rw [ContinuousLinearMap.sum_apply, inner_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.adjoint_inner_left, re_inner_self_eq]

lemma re_inner_le_opNorm {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (A : E →L[ℂ] E) (v : E) : (inner ℂ v (A v)).re ≤ ‖A‖ * ‖v‖ ^ 2 := by
  calc (inner ℂ v (A v)).re ≤ ‖inner ℂ v (A v)‖ := Complex.re_le_norm _
    _ ≤ ‖v‖ * ‖A v‖ := norm_inner_le_norm _ _
    _ ≤ ‖v‖ * (‖A‖ * ‖v‖) := mul_le_mul_of_nonneg_left (A.le_opNorm v) (norm_nonneg _)
    _ = ‖A‖ * ‖v‖ ^ 2 := by ring

lemma col_apply_le (T : I → Hil X →L[ℂ] Hil Z) {c : ℝ} (hc : Col T ^ 2 ≤ c) (ψ : Hil X) :
    ∑ y, ‖T y ψ‖ ^ 2 ≤ c * ‖ψ‖ ^ 2 := by
  rw [sum_norm_sq_eq_col]
  rw [col_sq_eq] at hc
  exact le_trans (re_inner_le_opNorm _ ψ) (mul_le_mul_of_nonneg_right hc (sq_nonneg _))

/-- From `a ^ 2 ≤ c * b * a` with `a, b ≥ 0`, conclude `a ≤ c * b`. -/
lemma le_of_sq_le_mul {a b c : ℝ} (ha : 0 ≤ a) (hcb : 0 ≤ c * b) (h : a ^ 2 ≤ c * b * a) :
    a ≤ c * b := by
  rcases eq_or_lt_of_le ha with h0 | hpos
  · rw [← h0]; exact hcb
  · nlinarith

lemma sqrt_bound {s c v : ℝ} (hc : 0 ≤ c) (h : s ≤ c * v ^ 2) (hv : 0 ≤ v) :
    Real.sqrt s ≤ Real.sqrt c * v := by
  rw [← Real.sqrt_sq hv, ← Real.sqrt_mul hc]
  exact Real.sqrt_le_sqrt h

lemma col_le_of (T : I → Hil X →L[ℂ] Hil Z) {c : ℝ} (hc0 : 0 ≤ c)
    (h : ∀ ψ, ∑ y, ‖T y ψ‖ ^ 2 ≤ c * ‖ψ‖ ^ 2) : Col T ^ 2 ≤ c := by
  rw [col_sq_eq]
  set A := ∑ y, (ContinuousLinearMap.adjoint (T y)).comp (T y) with hA
  apply ContinuousLinearMap.opNorm_le_bound _ hc0 (fun ψ => ?_)
  have e : A ψ = ∑ y, ContinuousLinearMap.adjoint (T y) (T y ψ) := by
    rw [hA, ContinuousLinearMap.sum_apply]; rfl
  have key : ‖A ψ‖ ^ 2 = ∑ y, (inner ℂ (T y ψ) (T y (A ψ))).re := by
    rw [← re_inner_self_eq, ← Complex.re_sum]
    congr 1
    calc inner ℂ (A ψ) (A ψ) = inner ℂ (∑ y, ContinuousLinearMap.adjoint (T y) (T y ψ)) (A ψ) := by
          rw [← e]
      _ = _ := by
          rw [sum_inner]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [ContinuousLinearMap.adjoint_inner_left]
  have h1 : ‖A ψ‖ ^ 2 ≤ ∑ y, ‖T y ψ‖ * ‖T y (A ψ)‖ := by
    rw [key]
    refine Finset.sum_le_sum (fun y _ => ?_)
    exact le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ (fun y => ‖T y ψ‖) (fun y => ‖T y (A ψ)‖)
  have h3 := sqrt_bound hc0 (h ψ) (norm_nonneg ψ)
  have h4 := sqrt_bound hc0 (h (A ψ)) (norm_nonneg (A ψ))
  have h5 : ‖A ψ‖ ^ 2 ≤ c * ‖ψ‖ * ‖A ψ‖ := by
    have hsc : Real.sqrt c * Real.sqrt c = c := Real.mul_self_sqrt hc0
    calc ‖A ψ‖ ^ 2 ≤ Real.sqrt (∑ y, ‖T y ψ‖ ^ 2) * Real.sqrt (∑ y, ‖T y (A ψ)‖ ^ 2) :=
          le_trans h1 h2
      _ ≤ (Real.sqrt c * ‖ψ‖) * (Real.sqrt c * ‖A ψ‖) :=
          mul_le_mul h3 h4 (Real.sqrt_nonneg _) (by positivity)
      _ = (Real.sqrt c * Real.sqrt c) * ‖ψ‖ * ‖A ψ‖ := by ring
      _ = c * ‖ψ‖ * ‖A ψ‖ := by rw [hsc]
  exact le_of_sq_le_mul (norm_nonneg _) (mul_nonneg hc0 (norm_nonneg _)) h5

lemma row_apply_le (T : I → Hil X →L[ℂ] Hil Z) {c : ℝ} (hc0 : 0 ≤ c) (hc : Row T ^ 2 ≤ c)
    (ψ : I → Hil X) : ‖∑ y, T y (ψ y)‖ ^ 2 ≤ c * ∑ y, ‖ψ y‖ ^ 2 := by
  rw [row_sq_eq] at hc
  set u := ∑ y, T y (ψ y) with hu
  have key : ‖u‖ ^ 2 = ∑ y, (inner ℂ (ContinuousLinearMap.adjoint (T y) u) (ψ y)).re := by
    rw [← re_inner_self_eq, ← Complex.re_sum]
    congr 1
    calc inner ℂ u u = inner ℂ u (∑ y, T y (ψ y)) := by rw [← hu]
      _ = _ := by
          rw [inner_sum]
          refine Finset.sum_congr rfl (fun y _ => ?_)
          rw [ContinuousLinearMap.adjoint_inner_left]
  have h1 : ‖u‖ ^ 2 ≤ ∑ y, ‖ContinuousLinearMap.adjoint (T y) u‖ * ‖ψ y‖ := by
    rw [key]
    refine Finset.sum_le_sum (fun y _ => ?_)
    exact le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
  have h2 := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun y => ‖ContinuousLinearMap.adjoint (T y) u‖) (fun y => ‖ψ y‖)
  have h3 : ∑ y, ‖ContinuousLinearMap.adjoint (T y) u‖ ^ 2 ≤ c * ‖u‖ ^ 2 := by
    rw [sum_norm_sq_eq_row]
    exact le_trans (re_inner_le_opNorm _ u) (mul_le_mul_of_nonneg_right hc (sq_nonneg _))
  have h4 := sqrt_bound hc0 h3 (norm_nonneg u)
  set S := ∑ y, ‖ψ y‖ ^ 2
  have hS : 0 ≤ S := Finset.sum_nonneg (fun y _ => sq_nonneg _)
  have h5 : ‖u‖ ^ 2 ≤ Real.sqrt c * Real.sqrt S * ‖u‖ := by
    calc ‖u‖ ^ 2 ≤ Real.sqrt (∑ y, ‖ContinuousLinearMap.adjoint (T y) u‖ ^ 2) * Real.sqrt S :=
          le_trans h1 h2
      _ ≤ (Real.sqrt c * ‖u‖) * Real.sqrt S :=
          mul_le_mul_of_nonneg_right h4 (Real.sqrt_nonneg _)
      _ = Real.sqrt c * Real.sqrt S * ‖u‖ := by ring
  have h6 := le_of_sq_le_mul (norm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) h5
  have h7 : ‖u‖ ^ 2 ≤ (Real.sqrt c * Real.sqrt S) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) h6 2
  rw [mul_pow, Real.sq_sqrt hc0, Real.sq_sqrt hS] at h7
  exact h7

lemma row_le_of (T : I → Hil X →L[ℂ] Hil Z) {c : ℝ} (hc0 : 0 ≤ c)
    (h : ∀ ψ : I → Hil X, ‖∑ y, T y (ψ y)‖ ^ 2 ≤ c * ∑ y, ‖ψ y‖ ^ 2) : Row T ^ 2 ≤ c := by
  rw [row_sq_eq]
  set B := ∑ y, (T y).comp (ContinuousLinearMap.adjoint (T y)) with hB
  apply ContinuousLinearMap.opNorm_le_bound _ hc0 (fun w => ?_)
  have e : B w = ∑ y, T y (ContinuousLinearMap.adjoint (T y) w) := by
    rw [hB, ContinuousLinearMap.sum_apply]; rfl
  have h1 := h (fun y => ContinuousLinearMap.adjoint (T y) w)
  rw [← e, sum_norm_sq_eq_row, ← hB] at h1
  have h2 : ‖B w‖ ^ 2 ≤ c * ‖w‖ * ‖B w‖ := by
    calc ‖B w‖ ^ 2 ≤ c * (inner ℂ w (B w)).re := h1
      _ ≤ c * (‖w‖ * ‖B w‖) := by
          apply mul_le_mul_of_nonneg_left _ hc0
          exact le_trans (Complex.re_le_norm _) (norm_inner_le_norm _ _)
      _ = c * ‖w‖ * ‖B w‖ := by ring
  exact le_of_sq_le_mul (norm_nonneg _) (mul_nonneg hc0 (norm_nonneg _)) h2

end ColRow

end W31P

namespace W31P

variable {N : ℕ}

lemma Kr_le_Lsub (r : ℕ) : Kr N r ≤ Lsub N r := by
  rintro a ⟨w, rfl⟩
  exact adjGam_mem r w

lemma ProjK_mem_Lsub (r : ℕ) (v : Hil (PartialPerm N)) : ProjK N r v ∈ Lsub N r :=
  Kr_le_Lsub r (Submodule.starProjection_apply_mem _ _)

lemma ProjK_of_mem {r : ℕ} {a : Hil (PartialPerm N)} (ha : a ∈ Kr N r) : ProjK N r a = a := by
  unfold ProjK; rw [Submodule.starProjection_eq_self_iff]; exact ha

lemma Lproj_mem (j : ℕ) (v : Hil (PartialPerm N)) : Lproj N j v ∈ Lsub N j := by
  unfold Lproj
  rw [ContinuousLinearMap.sum_apply]
  refine Submodule.sum_mem _ (fun f hf => ?_)
  rw [ketBra_apply]
  refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨f, ?_, rfl⟩)
  simpa [levelSet] using hf

lemma one_sub_ProjK_mem {j : ℕ} {b : Hil (PartialPerm N)} (hb : b ∈ Lsub N j) :
    (1 - ProjK N j) b ∈ Lsub N j := by
  rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
  exact Submodule.sub_mem _ hb (ProjK_mem_Lsub j b)

lemma Vr_mem_Kr (r : ℕ) (ψ : Hil (Equiv.Perm (Fin N))) : Vr N r ψ ∈ Kr N r := by
  unfold Vr
  exact ⟨GramInv N r ψ, rfl⟩

lemma norm_Vr_le (r : ℕ) (ψ : Hil (Equiv.Perm (Fin N))) : ‖Vr N r ψ‖ ≤ ‖ψ‖ := by
  have h := (lemma_4_10 (N := N) (r := r)).2.2.1
  calc ‖Vr N r ψ‖ ≤ ‖Vr N r‖ * ‖ψ‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ 1 * ‖ψ‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
    _ = ‖ψ‖ := one_mul _

lemma adjGam0_uniform (hN : 1 ≤ N) : ContinuousLinearMap.adjoint (Gam N 0) (uniformPerm N) = ket ⊥ := by
  ext g
  rw [← inner_ket_left, ContinuousLinearMap.adjoint_inner_right, ket_apply]
  unfold Gam
  rw [ContinuousLinearMap.comp_apply, synth_ket]
  by_cases hg : g = ⊥
  · subst hg
    rw [if_pos ((size_eq_zero_iff _).mpr rfl), completion_bot, ProjLevel_of_mem uniformPerm_mem,
      inner_self_eq_norm_sq_to_K, norm_uniformPerm, if_pos rfl]
    simp
  · rw [if_neg (fun h => hg ((size_eq_zero_iff g).mp h)), map_zero, inner_zero_left, if_neg hg]

lemma Lsub0_le_K0 (hN : 1 ≤ N) {b : Hil (PartialPerm N)} (hb : b ∈ Lsub N 0) : b ∈ Kr N 0 := by
  rw [Lsub_zero_eq hb]
  refine Submodule.smul_mem _ _ ?_
  rw [← adjGam0_uniform hN]
  exact ⟨uniformPerm N, rfl⟩

lemma injFour_apply {X : Type} [Fintype X] [DecidableEq X] (i : Fin 4) (w : Hil X) (j : Fin 4)
    (p : X) : injFour i w (j, p) = if j = i then w p else 0 := by
  unfold injFour
  rw [ContinuousLinearMap.sum_apply, sum_apply']
  simp only [ketBra_apply, inner_ket_left, PiLp.smul_apply, ket_apply, smul_eq_mul, Prod.mk.injEq]
  rw [Finset.sum_eq_single p]
  · by_cases h : j = i <;> simp [h, eq_comm]
  · intro q _ hq; simp [Ne.symm hq]
  · simp

lemma norm_sq_injFour {X : Type} [Fintype X] [DecidableEq X] (a b c d : Hil X) :
    ‖injFour 0 a + injFour 1 b + injFour 2 c + injFour 3 d‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 + ‖d‖ ^ 2 := by
  rw [norm_sq_eq_sum, Fintype.sum_prod_type, Fin.sum_univ_four, norm_sq_eq_sum a, norm_sq_eq_sum b,
    norm_sq_eq_sum c, norm_sq_eq_sum d]
  simp only [PiLp.add_apply, injFour_apply]
  simp

lemma Theta_apply_of_mem (x y : Fin N) (r : ℕ) {a : Hil (PartialPerm N)} (ha : a ∈ Kr N r) :
    Theta x y r a =
      injFour 0 (Bim N (r + 1) (Lproj N (r + 1) (compM x y a))) +
      injFour 1 (Bdom N (r + 1) (Lproj N (r + 1) (compM x y a))) +
      injFour 2 (Bim N r (Lproj N r (compM x y a))) +
      injFour 3 (Bdom N r (Lproj N r (compM x y a))) := by
  unfold Theta
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.add_apply]
  rw [ProjK_of_mem ha]

lemma zSum_apply (x y : Fin N) (r : ℕ) (ψ : Hil (Equiv.Perm (Fin N))) :
    zSum x y r ψ = (1 - ProjK N (r + 1)) (Lproj N (r + 1) (compM x y (Vr N r ψ))) +
      (1 - ProjK N r) (Lproj N r (compM x y (Vr N r ψ))) := by
  unfold zSum zPlus zZero
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.comp_apply]

/-- The key pointwise estimate behind (23). -/
lemma z_bound {r : ℕ} (h : 3 * r + 2 ≤ N) {bp b0 : Hil (PartialPerm N)} (hbp : bp ∈ Lsub N (r + 1))
    (hb0 : b0 ∈ Lsub N r) :
    ‖(1 - ProjK N (r + 1)) bp + (1 - ProjK N r) b0‖ ^ 2 ≤
      2 * (‖Bim N (r + 1) bp‖ ^ 2 + ‖Bdom N (r + 1) bp‖ ^ 2 + ‖Bim N r b0‖ ^ 2 +
        ‖Bdom N r b0‖ ^ 2) := by
  have horth : inner ℂ ((1 - ProjK N (r + 1)) bp) ((1 - ProjK N r) b0) = 0 :=
    Lsub_orth (by omega) (one_sub_ProjK_mem hbp) (one_sub_ProjK_mem hb0)
  have e : ‖(1 - ProjK N (r + 1)) bp + (1 - ProjK N r) b0‖ ^ 2 =
      ‖(1 - ProjK N (r + 1)) bp‖ ^ 2 + ‖(1 - ProjK N r) b0‖ ^ 2 := by
    have := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ horth
    rw [sq, sq, sq]; exact this
  rw [e]
  have h1 : ‖(1 - ProjK N (r + 1)) bp‖ ^ 2 ≤
      2 * (‖Bdom N (r + 1) bp‖ ^ 2 + ‖Bim N (r + 1) bp‖ ^ 2) := by
    have := (lemma_4_11 (N := N) (j := r + 1) (by omega)).2 (by omega) bp hbp
    rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
    exact this
  have h2 : ‖(1 - ProjK N r) b0‖ ^ 2 ≤ 2 * (‖Bdom N r b0‖ ^ 2 + ‖Bim N r b0‖ ^ 2) := by
    rcases Nat.eq_zero_or_pos r with hr | hr
    · subst hr
      have hK := Lsub0_le_K0 (by omega) hb0
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply, ProjK_of_mem hK, sub_self,
        norm_zero, show (0 : ℝ) ^ 2 = 0 by norm_num]
      positivity
    · have := (lemma_4_11 (N := N) (j := r) (by omega)).2 (by omega) b0 hb0
      rw [ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
      exact this
  linarith

end W31P

theorem solution {N r : ℕ} (h : 3 * r + 2 ≤ N) (x : Fin N) :
    Col (fun y => zSum x y r) ^ 2 ≤ 64 / ((N : ℝ) - r) ∧
    Row (fun y => zSum x y r) ^ 2 ≤ 64 / ((N : ℝ) - r) ∧
    Col (fun y => hZero x y r) ^ 2 ≤ 32 / ((N : ℝ) - r) ∧
    Row (fun y => hZero x y r) ^ 2 ≤ 32 / ((N : ℝ) - r) ∧
    Col (fun y => hMinus x y r) ^ 2 ≤ 24 / ((N : ℝ) - r) ∧
    Row (fun y => hMinus x y r) ^ 2 ≤ 24 / ((N : ℝ) - r) := by
  have hR : (3 * r + 2 : ℝ) ≤ N := by exact_mod_cast h
  have hm : (0 : ℝ) < (N : ℝ) - r := by linarith
  have hr : (r : ℝ) ≤ (N : ℝ) - r := by linarith
  have h13 := lemma_4_13 (N := N) (r := r) hr x
  have h15 := lemma_4_15 (N := N) (r := r) h x
  have h16 := lemma_4_16 (N := N) (r := r) h x
  have hc8 : (0 : ℝ) ≤ 8 / ((N : ℝ) - r) := by positivity
  have hc22 : (0 : ℝ) ≤ 22 / ((N : ℝ) - r) := by positivity
  have hc64 : (0 : ℝ) ≤ 64 / ((N : ℝ) - r) := by positivity
  refine ⟨?_, ?_, h15.1, h15.2, h16.1, h16.2⟩
  · -- column bound for `z⁺ ⊕ z⁰`
    apply W31P.col_le_of _ hc64
    intro ψ
    set a := Vr N r ψ with ha
    have haK : a ∈ Kr N r := W31P.Vr_mem_Kr r ψ
    have hpt : ∀ y, ‖zSum x y r ψ‖ ^ 2 ≤ 2 * ‖Theta x y r a‖ ^ 2 := by
      intro y
      rw [W31P.zSum_apply, ← ha, W31P.Theta_apply_of_mem x y r haK, W31P.norm_sq_injFour]
      exact W31P.z_bound h (W31P.Lproj_mem _ _) (W31P.Lproj_mem _ _)
    have hcol := W31P.col_apply_le (fun y => Theta x y r) h13.1 a
    have hna : ‖a‖ ^ 2 ≤ ‖ψ‖ ^ 2 := pow_le_pow_left₀ (norm_nonneg _) (W31P.norm_Vr_le r ψ) 2
    calc ∑ y, ‖zSum x y r ψ‖ ^ 2 ≤ ∑ y, 2 * ‖Theta x y r a‖ ^ 2 :=
          Finset.sum_le_sum (fun y _ => hpt y)
      _ = 2 * ∑ y, ‖Theta x y r a‖ ^ 2 := by rw [Finset.mul_sum]
      _ ≤ 2 * (8 / ((N : ℝ) - r) * ‖a‖ ^ 2) := by linarith
      _ ≤ 2 * (8 / ((N : ℝ) - r) * ‖ψ‖ ^ 2) := by
          have := mul_le_mul_of_nonneg_left hna hc8; linarith
      _ ≤ 64 / ((N : ℝ) - r) * ‖ψ‖ ^ 2 := by
          have h1 : 2 * (8 / ((N : ℝ) - r)) ≤ 64 / ((N : ℝ) - r) := by
            rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hm.le; norm_num
          nlinarith [sq_nonneg ‖ψ‖]
  · -- row bound for `z⁺ ⊕ z⁰`
    apply W31P.row_le_of _ hc64
    intro ψ
    set a : Fin N → Hil (PartialPerm N) := fun y => Vr N r (ψ y) with ha
    have haK : ∀ y, a y ∈ Kr N r := fun y => W31P.Vr_mem_Kr r (ψ y)
    set Bp := ∑ y, Lproj N (r + 1) (compM x y (a y)) with hBp
    set B0 := ∑ y, Lproj N r (compM x y (a y)) with hB0
    have hBpL : Bp ∈ Lsub N (r + 1) :=
      Submodule.sum_mem _ (fun y _ => W31P.Lproj_mem _ _)
    have hB0L : B0 ∈ Lsub N r := Submodule.sum_mem _ (fun y _ => W31P.Lproj_mem _ _)
    have hz : ∑ y, zSum x y r (ψ y) = (1 - ProjK N (r + 1)) Bp + (1 - ProjK N r) B0 := by
      simp only [W31P.zSum_apply, hBp, hB0, map_sum, Finset.sum_add_distrib, ha]
    have hT : ∑ y, Theta x y r (a y) =
        injFour 0 (Bim N (r + 1) Bp) + injFour 1 (Bdom N (r + 1) Bp) +
          injFour 2 (Bim N r B0) + injFour 3 (Bdom N r B0) := by
      simp only [fun y => W31P.Theta_apply_of_mem x y r (haK y), hBp, hB0, map_sum,
        Finset.sum_add_distrib]
    have hrow := W31P.row_apply_le (fun y => Theta x y r) hc22 h13.2 a
    rw [hT, W31P.norm_sq_injFour] at hrow
    have hna : ∑ y, ‖a y‖ ^ 2 ≤ ∑ y, ‖ψ y‖ ^ 2 :=
      Finset.sum_le_sum (fun y _ => pow_le_pow_left₀ (norm_nonneg _) (W31P.norm_Vr_le r (ψ y)) 2)
    have hS : 0 ≤ ∑ y, ‖ψ y‖ ^ 2 := Finset.sum_nonneg (fun y _ => sq_nonneg _)
    rw [hz]
    calc ‖(1 - ProjK N (r + 1)) Bp + (1 - ProjK N r) B0‖ ^ 2
        ≤ 2 * (‖Bim N (r + 1) Bp‖ ^ 2 + ‖Bdom N (r + 1) Bp‖ ^ 2 + ‖Bim N r B0‖ ^ 2 +
            ‖Bdom N r B0‖ ^ 2) := W31P.z_bound h hBpL hB0L
      _ ≤ 2 * (22 / ((N : ℝ) - r) * ∑ y, ‖a y‖ ^ 2) := by linarith
      _ ≤ 2 * (22 / ((N : ℝ) - r) * ∑ y, ‖ψ y‖ ^ 2) := by
          have := mul_le_mul_of_nonneg_left hna hc22; linarith
      _ ≤ 64 / ((N : ℝ) - r) * ∑ y, ‖ψ y‖ ^ 2 := by
          have h1 : 2 * (22 / ((N : ℝ) - r)) ≤ 64 / ((N : ℝ) - r) := by
            rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ hm.le; norm_num
          nlinarith
