-- Prove2me | solution 1 for TBSGStrategyIteration.exists_optimal_profile
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T13:55:03.195095+00:00
-- url     : https://prove2.me/submissions/293f9b6c-d427-4187-935a-35011ef2d4bb

import Mathlib
import Definitions.hex_b9.hex_e2.Def_TBSGStrategyIteration_IsOptimal

namespace P1TBSG
open TBSGStrategyIteration Matrix

variable {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]

/-- row-stochastic matrices -/
def Stoch (M : Matrix S S ℝ) : Prop := (∀ i j, 0 ≤ M i j) ∧ ∀ i, ∑ j, M i j = 1

lemma stoch_one : Stoch (1 : Matrix S S ℝ) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · by_cases h : i = j <;> simp [Matrix.one_apply, h]
  · simp [Matrix.one_apply]

lemma stoch_mul {M N : Matrix S S ℝ} (hM : Stoch M) (hN : Stoch N) : Stoch (M * N) := by
  refine ⟨fun i j => ?_, fun i => ?_⟩
  · simp only [Matrix.mul_apply]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hM.1 i k) (hN.1 k j)
  · simp only [Matrix.mul_apply]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hN.2, mul_one, hM.2]

lemma stoch_pow {M : Matrix S S ℝ} (hM : Stoch M) (k : ℕ) : Stoch (M ^ k) := by
  induction k with
  | zero => simpa using stoch_one
  | succ k ih => rw [pow_succ]; exact stoch_mul ih hM

lemma stoch_le_one {M : Matrix S S ℝ} (hM : Stoch M) (i j : S) : M i j ≤ 1 := by
  rw [← hM.2 i]
  exact Finset.single_le_sum (fun k _ => hM.1 i k) (Finset.mem_univ j)

/-- comparison lemma -/
lemma nonpos_of_le {M : Matrix S S ℝ} (hM : Stoch M) {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (u : S → ℝ) (hu : ∀ i, u i ≤ γ * ∑ j, M i j * u j) : ∀ i, u i ≤ 0 := by
  intro i0
  by_contra hpos
  push_neg at hpos
  obtain ⟨i1, -, hi1⟩ := Finset.exists_max_image Finset.univ u ⟨i0, Finset.mem_univ _⟩
  have hm : 0 < u i1 := lt_of_lt_of_le hpos (hi1 i0 (Finset.mem_univ _))
  have h1 : ∑ j, M i1 j * u j ≤ u i1 := by
    calc ∑ j, M i1 j * u j ≤ ∑ j, M i1 j * u i1 :=
          Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hi1 j (Finset.mem_univ _)) (hM.1 i1 j)
      _ = u i1 := by rw [← Finset.sum_mul, hM.2, one_mul]
  have := hu i1
  nlinarith

lemma transMat_stoch (G : Game S A) (π : Profile G) : Stoch π.transMat :=
  ⟨fun i j => G.P_nonneg _ j, fun i => G.P_sum_one _⟩

/-- Bellman equation for the value of a profile. -/
lemma value_bellman (G : Game S A) (π : Profile G) (i : S) :
    value G π i = G.c (π.act i) + G.γ * ∑ j, G.P (π.act i) j * value G π j := by
  set M := π.transMat with hMdef
  set d : S → ℝ := fun i => G.c (π.act i) with hd
  have hM := transMat_stoch G π
  set f : ℕ → S → ℝ := fun k => G.γ ^ k • (M ^ k).mulVec d with hf
  have hγ0 := G.γ_pos
  have hγ1 := G.γ_lt_one
  have hsum : Summable f := by
    rw [Pi.summable]
    intro i
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one hγ0.le hγ1).mul_left (∑ j, |d j|)) (fun k => ?_)
    simp only [hf, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul, abs_pow,
      abs_of_pos hγ0]
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg hγ0.le k)
    simp only [Matrix.mulVec, dotProduct]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [abs_mul, abs_of_nonneg ((stoch_pow hM k).1 i j)]
    exact mul_le_of_le_one_left (abs_nonneg _) (stoch_le_one (stoch_pow hM k) i j)
  have hv : value G π = ∑' k, f k := rfl
  have hH : HasSum f (value G π) := by rw [hv]; exact hsum.hasSum
  have hshift := (hasSum_nat_add_iff' 1).mpr hH
  let L : (S → ℝ) →ₗ[ℝ] (S → ℝ) := Matrix.mulVecLin (G.γ • M)
  have hL : Continuous L := LinearMap.continuous_of_finiteDimensional L
  have hmap := hH.map L hL
  have heq : (fun k => f (k + 1)) = L ∘ f := by
    funext k
    simp only [hf, Function.comp, L, Matrix.mulVecLin_apply, pow_succ', Matrix.smul_mulVec,
      Matrix.mulVec_smul, Matrix.mulVec_mulVec, smul_smul]
    rw [Matrix.smul_mul, Matrix.smul_mulVec, smul_smul, mul_comm]
  rw [heq] at hshift
  have hu := hshift.unique hmap
  simp only [Finset.range_one, Finset.sum_singleton, hf, pow_zero, one_smul, Matrix.one_mulVec] at hu
  have := congrFun hu i
  simp only [Pi.sub_apply, L, Matrix.mulVecLin_apply, Matrix.smul_mulVec, Pi.smul_apply,
    smul_eq_mul] at this
  simp only [Matrix.mulVec, dotProduct, hMdef, Profile.transMat] at this
  linarith

lemma le_value (G : Game S A) (π : Profile G) (w : S → ℝ)
    (hw : ∀ i, w i ≤ G.c (π.act i) + G.γ * ∑ j, G.P (π.act i) j * w j) : ∀ i, w i ≤ value G π i := by
  have := nonpos_of_le (transMat_stoch G π) G.γ_pos G.γ_lt_one (fun i => w i - value G π i) (by
    intro i
    have h1 := hw i
    have h2 := value_bellman G π i
    simp only [Profile.transMat, mul_sub, Finset.sum_sub_distrib]
    linarith)
  intro i; linarith [this i]

lemma value_le (G : Game S A) (π : Profile G) (w : S → ℝ)
    (hw : ∀ i, G.c (π.act i) + G.γ * ∑ j, G.P (π.act i) j * w j ≤ w i) : ∀ i, value G π i ≤ w i := by
  have := nonpos_of_le (transMat_stoch G π) G.γ_pos G.γ_lt_one (fun i => value G π i - w i) (by
    intro i
    have h1 := hw i
    have h2 := value_bellman G π i
    simp only [Profile.transMat, mul_sub, Finset.sum_sub_distrib]
    linarith)
  intro i; linarith [this i]

noncomputable def Q (G : Game S A) (u : S → ℝ) (a : A) : ℝ := G.c a + G.γ * ∑ j, G.P a j * u j

def acts (G : Game S A) (i : S) : Finset A := Finset.univ.filter (fun a => G.src a = i)

lemma acts_ne (G : Game S A) (i : S) : (acts G i).Nonempty := by
  obtain ⟨a, ha⟩ := G.actions_nonempty i
  exact ⟨a, by simp [acts, ha]⟩

noncomputable def T (G : Game S A) (u : S → ℝ) : S → ℝ := fun i =>
  if i ∈ G.S1 then (acts G i).inf' (acts_ne G i) (Q G u) else (acts G i).sup' (acts_ne G i) (Q G u)

lemma Q_lip (G : Game S A) (u w : S → ℝ) (a : A) : |Q G u a - Q G w a| ≤ G.γ * dist u w := by
  have : Q G u a - Q G w a = G.γ * ∑ j, G.P a j * (u j - w j) := by
    simp only [Q, mul_sub, Finset.sum_sub_distrib]; ring
  rw [this, abs_mul, abs_of_pos G.γ_pos]
  apply mul_le_mul_of_nonneg_left _ G.γ_pos.le
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |G.P a j * (u j - w j)| ≤ ∑ j, G.P a j * dist u w := by
        apply Finset.sum_le_sum; intro j _
        rw [abs_mul, abs_of_nonneg (G.P_nonneg a j)]
        apply mul_le_mul_of_nonneg_left _ (G.P_nonneg a j)
        rw [← Real.dist_eq]; exact dist_le_pi_dist u w j
    _ = dist u w := by rw [← Finset.sum_mul, G.P_sum_one, one_mul]

lemma T_lip (G : Game S A) (u w : S → ℝ) : dist (T G u) (T G w) ≤ G.γ * dist u w := by
  rw [dist_pi_le_iff (mul_nonneg G.γ_pos.le dist_nonneg)]
  intro i
  rw [Real.dist_eq]
  have hQ := fun a => abs_sub_le_iff.mp (Q_lip G u w a)
  simp only [T]
  split_ifs
  · rw [abs_sub_le_iff]; constructor
    · obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_inf' (acts_ne G i) (Q G w)
      rw [he]
      have := Finset.inf'_le (Q G u) ha
      linarith [(hQ a).1]
    · obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_inf' (acts_ne G i) (Q G u)
      rw [he]
      have := Finset.inf'_le (Q G w) ha
      linarith [(hQ a).2]
  · rw [abs_sub_le_iff]; constructor
    · obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' (acts_ne G i) (Q G u)
      rw [he]
      have := Finset.le_sup' (Q G w) ha
      linarith [(hQ a).1]
    · obtain ⟨a, ha, he⟩ := Finset.exists_mem_eq_sup' (acts_ne G i) (Q G w)
      rw [he]
      have := Finset.le_sup' (Q G u) ha
      linarith [(hQ a).2]

lemma T_contr (G : Game S A) : ContractingWith ⟨G.γ, G.γ_pos.le⟩ (T G) := by
  refine ⟨by show G.γ < 1; exact G.γ_lt_one, LipschitzWith.of_dist_le_mul fun u w => ?_⟩
  exact T_lip G u w

theorem existence (G : Game S A) : ∃ π : Profile G, IsOptimal G π := by
  set v := ContractingWith.fixedPoint (T G) (T_contr G) with hvdef
  have hfix : T G v = v := ContractingWith.fixedPoint_isFixedPt (f := T G) (T_contr G)
  have hmin : ∀ i, ∃ a ∈ acts G i, (acts G i).inf' (acts_ne G i) (Q G v) = Q G v a :=
    fun i => Finset.exists_mem_eq_inf' (acts_ne G i) (Q G v)
  have hmax : ∀ i, ∃ a ∈ acts G i, (acts G i).sup' (acts_ne G i) (Q G v) = Q G v a :=
    fun i => Finset.exists_mem_eq_sup' (acts_ne G i) (Q G v)
  choose amin hamin hemin using hmin
  choose amax hamax hemax using hmax
  let σ : Strat1 G := ⟨fun i => amin i, fun i => by have := hamin i; simpa [acts] using this⟩
  let τ : Strat2 G := ⟨fun i => amax i, fun i => by have := hamax i; simpa [acts] using this⟩
  have hv : ∀ i, v i = T G v i := fun i => (congrFun hfix i).symm
  -- v is a fixed point of the Bellman operator of every profile using σ resp. τ in the right way
  have key1 : ∀ σ' : Strat1 G, ∀ i, v i ≤ Q G v (Profile.act (G := G) (σ', τ) i) := by
    intro σ' i
    rw [hv i]
    simp only [T, Profile.act]
    split_ifs with h
    · apply Finset.inf'_le
      have := σ'.act_mem ⟨i, h⟩
      simp [acts, this]
    · rw [hemax i]
  have key2 : ∀ τ' : Strat2 G, ∀ i, Q G v (Profile.act (G := G) (σ, τ') i) ≤ v i := by
    intro τ' i
    rw [hv i]
    simp only [T, Profile.act]
    split_ifs with h
    · rw [hemin i]
    · apply Finset.le_sup'
      have := τ'.act_mem ⟨i, h⟩
      simp [acts, this]
  have hval : value G (σ, τ) = v := by
    funext i
    apply le_antisymm
    · exact value_le G (σ, τ) v (fun i => key2 τ i) i
    · exact le_value G (σ, τ) v (fun i => key1 σ i) i
  refine ⟨(σ, τ), ?_, ?_⟩
  · intro σ' i
    show value G (σ, τ) i ≤ value G (σ', τ) i
    rw [hval]
    exact le_value G (σ', τ) v (fun i => key1 σ' i) i
  · intro τ' i
    show value G (σ, τ') i ≤ value G (σ, τ) i
    rw [hval]
    exact value_le G (σ, τ') v (fun i => key2 τ' i) i

end P1TBSG

open TBSGStrategyIteration in
theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (G : Game S A) :
    (∃ π : Profile G, IsOptimal G π) ∧
      ∀ π π' : Profile G, IsOptimal G π → IsOptimal G π' → value G π = value G π' := by
  refine ⟨P1TBSG.existence G, ?_⟩
  rintro ⟨σ, τ⟩ ⟨σ', τ'⟩ ⟨h1, h2⟩ ⟨h1', h2'⟩
  apply le_antisymm
  · calc value G (σ, τ) ≤ value G (σ', τ) := h1 σ'
      _ ≤ value G (σ', τ') := h2' τ
  · calc value G (σ', τ') ≤ value G (σ, τ') := h1' σ
      _ ≤ value G (σ, τ) := h2 τ'
