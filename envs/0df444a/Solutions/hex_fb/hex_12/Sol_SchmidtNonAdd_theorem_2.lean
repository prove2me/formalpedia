-- Prove2me | solution 1 for SchmidtNonAdd.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-08T16:21:22.949132+00:00
-- url     : https://prove2.me/submissions/0b0fa5e7-9e9d-45cb-8d52-20366961f111

import Mathlib
import Definitions.hex_a3.hex_ad.Def_SchmidtNonAdd_Coherence
import Theorems.hex_72.hex_98.Thm_SchmidtNonAdd_eq_18
import Theorems.hex_16.hex_18.Thm_SchmidtNonAdd_theorem_1

open Filter Topology
open scoped Matrix ComplexOrder

noncomputable section

open SchmidtNonAdd

private lemma omega_apply (α : ℝ) (a b : Fin 2) :
    omega α a b = if a = b then ((1 / 2 : ℝ) : ℂ) else ((α / 2 : ℝ) : ℂ) := by
  have hsqrt : (1 / Real.sqrt 2 : ℝ) * (1 / Real.sqrt 2 : ℝ) = 1 / 2 := by
    rw [one_div_mul_one_div, ← sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hmax : maxCoh 2 a b = ((1 / 2 : ℝ) : ℂ) := by
    simp only [maxCoh, proj, Matrix.of_apply, Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast hsqrt
  simp only [omega, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, hmax]
  split_ifs
  · push_cast; ring
  · push_cast; ring

private lemma coherenceSet_tensorPow_omega_nonempty (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (k : ℕ) :
    {r : ℕ | ∃ (m : ℕ) (v : Fin m → (Fin k → Fin 2) → ℂ),
      (∀ a, coherenceRankVec (v a) ≤ r) ∧ tensorPow (omega α) k = ∑ a, proj (v a)}.Nonempty := by
  let u : Fin 3 → Fin 2 → ℂ := fun s i =>
    match s with
    | ⟨0, _⟩ => if i = 0 then ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ) else 0
    | ⟨1, _⟩ => if i = 1 then ((Real.sqrt ((1 - α) / 2) : ℝ) : ℂ) else 0
    | ⟨2, _⟩ => ((Real.sqrt (α / 2) : ℝ) : ℂ)
  have homega_decomp : omega α = ∑ s : Fin 3, proj (u s) := by
    ext a b
    rw [omega_apply, Matrix.sum_apply, Fin.sum_univ_three]
    have hsq1 : Real.sqrt ((1 - α) / 2) * Real.sqrt ((1 - α) / 2) = (1 - α) / 2 :=
      Real.mul_self_sqrt (by linarith)
    have hsq2 : Real.sqrt (α / 2) * Real.sqrt (α / 2) = α / 2 :=
      Real.mul_self_sqrt (by linarith)
    fin_cases a <;> fin_cases b <;>
      simp only [proj, Matrix.of_apply, u, ↓reduceIte, Fin.zero_eta, Fin.mk_one, Fin.reduceEq,
        map_zero, mul_zero, zero_mul, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal]
    · norm_cast; rw [hsq1, hsq2]; ring
    · norm_cast; exact hsq2.symm
    · norm_cast; exact hsq2.symm
    · norm_cast; rw [hsq1, hsq2]; ring
  let eIdx : (Fin k → Fin 3) ≃ Fin (Fintype.card (Fin k → Fin 3)) := Fintype.equivFin (Fin k → Fin 3)
  refine ⟨Fintype.card (Fin k → Fin 2), Fintype.card (Fin k → Fin 3),
    fun a i => ∏ j : Fin k, u (eIdx.symm a j) (i j), ?_, ?_⟩
  · intro a
    calc coherenceRankVec (fun i => ∏ j : Fin k, u (eIdx.symm a j) (i j))
        ≤ (Set.univ : Set (Fin k → Fin 2)).ncard := Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
      _ = Fintype.card (Fin k → Fin 2) := by rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  · ext i j
    simp only [tensorPow, Matrix.of_apply, homega_decomp, Matrix.sum_apply]
    rw [Fintype.prod_sum (fun t s => proj (u s) (i t) (j t))]
    rw [Fintype.sum_equiv eIdx _ (fun a => proj (fun x => ∏ t : Fin k, u (eIdx.symm a t) (x t)) i j)]
    intro f
    simp only [Equiv.symm_apply_apply, proj, Matrix.of_apply, Finset.prod_mul_distrib, star_prod]

private lemma coherenceNumber_tensorPow_mul (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (a b : ℕ) :
    coherenceNumber (tensorPow (omega α) (a + b)) ≤
      coherenceNumber (tensorPow (omega α) a) * coherenceNumber (tensorPow (omega α) b) := by
  have hmemA := Nat.sInf_mem (coherenceSet_tensorPow_omega_nonempty α hα0 hα1 a)
  have hmemB := Nat.sInf_mem (coherenceSet_tensorPow_omega_nonempty α hα0 hα1 b)
  rcases hmemA with ⟨m₁, v₁, hr₁, hd₁⟩
  rcases hmemB with ⟨m₂, v₂, hr₂, hd₂⟩
  apply Nat.sInf_le
  let eSplit : (Fin (a + b) → Fin 2) ≃ (Fin a → Fin 2) × (Fin b → Fin 2) :=
    { toFun := fun x => (fun i => x (Fin.castAdd b i), fun j => x (Fin.natAdd a j))
      invFun := fun p => Fin.append p.1 p.2
      left_inv := fun x => by
        funext k
        refine Fin.addCases ?_ ?_ k
        · intro i; simp [Fin.append_left]
        · intro j; simp [Fin.append_right]
      right_inv := fun p => by
        ext i
        · simp [Fin.append_left]
        · simp [Fin.append_right] }
  let ePair : (Fin m₁ × Fin m₂) ≃ Fin (Fintype.card (Fin m₁ × Fin m₂)) :=
    Fintype.equivFin (Fin m₁ × Fin m₂)
  let w : (Fin m₁ × Fin m₂) → (Fin (a + b) → Fin 2) → ℂ :=
    fun p x => v₁ p.1 (eSplit x).1 * v₂ p.2 (eSplit x).2
  refine ⟨Fintype.card (Fin m₁ × Fin m₂), fun t => w (ePair.symm t), ?_, ?_⟩
  · intro t
    dsimp only
    rcases h : ePair.symm t with ⟨s₁, s₂⟩
    have hsupp : Function.support (w (s₁, s₂)) =
        eSplit ⁻¹' (Function.support (v₁ s₁) ×ˢ Function.support (v₂ s₂)) := by
      ext x
      simp [w, Function.mem_support, Set.mem_prod]
    have hrank : coherenceRankVec (w (s₁, s₂)) =
        coherenceRankVec (v₁ s₁) * coherenceRankVec (v₂ s₂) := by
      rw [coherenceRankVec, hsupp, ← eSplit.image_symm_eq_preimage,
        Set.ncard_image_of_injective _ eSplit.symm.injective, Set.ncard_prod]
      rfl
    rw [hrank]
    exact Nat.mul_le_mul (hr₁ s₁) (hr₂ s₂)
  · ext x y
    rw [Matrix.sum_apply, Fintype.sum_equiv ePair.symm _ (fun p => proj (w p) x y) (fun _ => rfl),
      Fintype.sum_prod_type]
    have hprod_sum : (∑ s₁ : Fin m₁, ∑ s₂ : Fin m₂, proj (w (s₁, s₂)) x y) =
        (∑ s₁ : Fin m₁, proj (v₁ s₁) (eSplit x).1 (eSplit y).1) *
        (∑ s₂ : Fin m₂, proj (v₂ s₂) (eSplit x).2 (eSplit y).2) := by
      rw [Finset.sum_mul_sum]
      apply Finset.sum_congr rfl
      intro s₁ _
      apply Finset.sum_congr rfl
      intro s₂ _
      simp only [proj, Matrix.of_apply, w, star_mul']
      ring
    rw [hprod_sum]
    have h1 := congr_fun (congr_fun hd₁ (eSplit x).1) (eSplit y).1
    have h2 := congr_fun (congr_fun hd₂ (eSplit x).2) (eSplit y).2
    simp only [Matrix.sum_apply] at h1 h2
    rw [← h1, ← h2]
    simp only [tensorPow, Matrix.of_apply, eSplit, Equiv.coe_fn_mk]
    exact Fin.prod_univ_add (fun k => omega α (x k) (y k))

private lemma cohCostSeq_subadditive_limit (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) :
    ∃ L : ℝ, Tendsto (cohCostSeq (omega α)) atTop (𝓝 L) ∧
      Real.logb 2 (α + 1) ≤ L ∧
      ∀ m : ℕ, 1 ≤ m → L ≤ Real.logb 2 (coherenceNumber (tensorPow (omega α) m)) / m := by
  let f : ℕ → ℝ := fun k => Real.logb 2 (coherenceNumber (tensorPow (omega α) k))
  have hrc_ge_one : ∀ k : ℕ, (1 : ℝ) ≤ (coherenceNumber (tensorPow (omega α) k) : ℝ) := by
    intro k
    have h18 := (SchmidtNonAdd.eq_18 k α hα0 hα1).2
    have h1 : (1 : ℝ) ≤ (1 + α) ^ k := one_le_pow₀ (by linarith)
    exact le_trans h1 h18
  have hrc_pos : ∀ k : ℕ, (0 : ℝ) < (coherenceNumber (tensorPow (omega α) k) : ℝ) := fun k =>
    lt_of_lt_of_le zero_lt_one (hrc_ge_one k)
  have hf_sub : Subadditive f := by
    intro a b
    have hmul : (coherenceNumber (tensorPow (omega α) (a + b)) : ℝ) ≤
        (coherenceNumber (tensorPow (omega α) a) : ℝ) *
        (coherenceNumber (tensorPow (omega α) b) : ℝ) := by
      exact_mod_cast coherenceNumber_tensorPow_mul α hα0 hα1 a b
    calc f (a + b)
        = Real.logb 2 (coherenceNumber (tensorPow (omega α) (a + b))) := rfl
      _ ≤ Real.logb 2 ((coherenceNumber (tensorPow (omega α) a) : ℝ) *
            (coherenceNumber (tensorPow (omega α) b) : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) (hrc_pos (a + b)) hmul
      _ = f a + f b := Real.logb_mul (hrc_pos a).ne' (hrc_pos b).ne'
  have hf_nonneg : ∀ k : ℕ, 0 ≤ f k := fun k =>
    Real.logb_nonneg (by norm_num) (hrc_ge_one k)
  have hbdd : BddBelow (Set.range fun k : ℕ => f k / k) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨k, rfl⟩
    exact div_nonneg (hf_nonneg k) (Nat.cast_nonneg k)
  have htend : Tendsto (cohCostSeq (omega α)) atTop (𝓝 hf_sub.lim) := by
    change Tendsto (fun k : ℕ => f k / k) atTop (𝓝 hf_sub.lim)
    exact hf_sub.tendsto_lim hbdd
  refine ⟨hf_sub.lim, htend, ?_, ?_⟩
  · have hlb_ev : ∀ᶠ k : ℕ in atTop, Real.logb 2 (α + 1) ≤ cohCostSeq (omega α) k := by
      filter_upwards [Filter.eventually_ge_atTop 1] with k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have h18 := (SchmidtNonAdd.eq_18 k α hα0 hα1).2
      have h1α_pos : 0 < 1 + α := by linarith
      have hlog : Real.logb 2 ((1 + α) ^ k) ≤ f k :=
        Real.logb_le_logb_of_le (by norm_num) (pow_pos h1α_pos k) h18
      rw [Real.logb_pow] at hlog
      rw [cohCostSeq, le_div_iff₀ hk_pos, add_comm α 1]
      linarith
    exact ge_of_tendsto htend hlb_ev
  · intro m hm
    exact hf_sub.lim_le_div hbdd (by omega)

theorem solution (α : ℝ) (hα0 : 0 < α) (hα : α ≤ Real.sqrt 2 - 1) :
    Tendsto (cohCostSeq (omega α)) atTop (𝓝 (regCoherenceCost (omega α))) ∧
      1 / (⌊1 / Real.logb 2 (α + 1)⌋ : ℝ) ≥ regCoherenceCost (omega α) ∧
      regCoherenceCost (omega α) ≥ Real.logb 2 (α + 1) := by
  have hsqrt2_le : Real.sqrt 2 ≤ 2 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hα1 : α ≤ 1 := by linarith
  obtain ⟨L, htend, hlb, hub⟩ := cohCostSeq_subadditive_limit α hα0.le hα1
  have hreg : regCoherenceCost (omega α) = L := htend.limUnder_eq
  rw [hreg]
  refine ⟨htend, ?_, hlb⟩
  have hlog_pos : 0 < Real.logb 2 (α + 1) :=
    Real.logb_pos (by norm_num) (by linarith)
  have hlog_le : Real.logb 2 (α + 1) ≤ 1 / 2 := by
    have hle : α + 1 ≤ Real.sqrt 2 := by linarith
    calc Real.logb 2 (α + 1)
        ≤ Real.logb 2 (Real.sqrt 2) := Real.logb_le_logb_of_le (by norm_num) (by linarith) hle
      _ = Real.logb 2 ((2 : ℝ) ^ ((1 : ℝ) / 2)) := by rw [Real.sqrt_eq_rpow]
      _ = 1 / 2 := Real.logb_rpow (by norm_num) (by norm_num)
  have hinv_ge : (2 : ℝ) ≤ 1 / Real.logb 2 (α + 1) := by
    rw [le_div_iff₀ hlog_pos]
    linarith
  have hfloor_ge_int : (2 : ℤ) ≤ ⌊1 / Real.logb 2 (α + 1)⌋ :=
    Int.le_floor.mpr (by exact_mod_cast hinv_ge)
  let m : ℕ := ⌊1 / Real.logb 2 (α + 1)⌋.toNat
  have hm_cast : (m : ℝ) = (⌊1 / Real.logb 2 (α + 1)⌋ : ℝ) := by
    have h0 : (0 : ℤ) ≤ ⌊1 / Real.logb 2 (α + 1)⌋ := by omega
    exact_mod_cast Int.toNat_of_nonneg h0
  have hm_ge : 1 ≤ m := by omega
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_le_inv : (m : ℝ) ≤ 1 / Real.logb 2 (α + 1) := by
    rw [hm_cast]
    exact Int.floor_le _
  have hlog_le_inv_m : Real.logb 2 (α + 1) ≤ 1 / (m : ℝ) := by
    rw [le_div_iff₀ hm_pos]
    have := (le_div_iff₀ hlog_pos).mp hm_le_inv
    linarith
  have hα_le_m : α ≤ (2 : ℝ) ^ ((1 : ℝ) / m) - 1 := by
    have h1 : α + 1 ≤ (2 : ℝ) ^ ((1 : ℝ) / m) := by
      have h2 := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hlog_le_inv_m
      rwa [Real.rpow_logb (by norm_num) (by norm_num) (by linarith : 0 < α + 1)] at h2
    linarith
  have hrc_m : coherenceNumber (tensorPow (omega α) m) = 2 :=
    (SchmidtNonAdd.theorem_1 m hm_ge α hα0 hα_le_m).1
  have hL_le := hub m hm_ge
  rw [hrc_m, Nat.cast_ofNat, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), hm_cast] at hL_le
  exact hL_le
