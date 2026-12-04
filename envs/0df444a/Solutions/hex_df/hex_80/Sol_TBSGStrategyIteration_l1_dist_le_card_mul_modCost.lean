-- Prove2me | solution 1 for TBSGStrategyIteration.l1_dist_le_card_mul_modCost
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:25:47.794553+00:00
-- url     : https://prove2.me/submissions/e353d041-e72a-4561-848d-2b2e7054ff8b

import Mathlib
import Definitions.hex_9a.hex_c8.Def_TBSGStrategyIteration_flux
import Definitions.hex_3f.hex_e5.Def_TBSGStrategyIteration_modCost

open TBSGStrategyIteration

lemma tbsg_src_act {S A : Type*} [Fintype S] [DecidableEq S]
    {G : Game S A} (π : Profile G) (i : S) : G.src (π.act i) = i := by
  unfold Profile.act
  split_ifs with h
  · exact π.1.act_mem _
  · exact π.2.act_mem _

/-- `|(P_π^k w) i| ≤ ∑ |w j|`, since `P_π` is row stochastic. -/
lemma tbsg_pow_mulVec_abs_le {S A : Type*} [Fintype S] [DecidableEq S]
    {G : Game S A} (π : Profile G) (w : S → ℝ) (k : ℕ) (i : S) :
    |(π.transMat ^ k).mulVec w i| ≤ ∑ j, |w j| := by
  have hM : ∀ i j, 0 ≤ π.transMat i j := fun i j => G.P_nonneg _ _
  induction k generalizing i with
  | zero =>
    simpa using Finset.single_le_sum (f := fun j => |w j|) (fun j _ => abs_nonneg _)
      (Finset.mem_univ i)
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    calc |π.transMat.mulVec ((π.transMat ^ k).mulVec w) i|
        ≤ ∑ j, π.transMat i j * |(π.transMat ^ k).mulVec w j| := by
          simp only [Matrix.mulVec, dotProduct]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [abs_mul, abs_of_nonneg (hM i j)]
      _ ≤ ∑ j, π.transMat i j * ∑ j, |w j| := Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (ih j) (hM i j)
      _ = ∑ j, |w j| := by rw [← Finset.sum_mul]; simp [Profile.transMat, G.P_sum_one]

/-- The series `∑ γ^k P_π^k w` defining a value vector is summable for every `w`. -/
lemma tbsg_summable {S A : Type*} [Fintype S] [DecidableEq S]
    {G : Game S A} (π : Profile G) (w : S → ℝ) :
    Summable fun k : ℕ => G.γ ^ k • (π.transMat ^ k).mulVec w := by
  refine Pi.summable.2 fun i => ?_
  refine Summable.of_norm_bounded (g := fun k => G.γ ^ k * ∑ j, |w j|)
    ((summable_geometric_of_lt_one G.γ_pos.le G.γ_lt_one).mul_right _) fun k => ?_
  simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_mul,
    abs_of_pos (pow_pos G.γ_pos k)]
  exact mul_le_mul_of_nonneg_left (tbsg_pow_mulVec_abs_le π w k i) (pow_pos G.γ_pos k).le

/-- `valueWith` is linear in the cost: a finite combination `d_π = ∑ cᵢ • wᵢ` of action-cost
vectors gives `∑ cᵢ • valueWith wᵢ`. -/
lemma tbsg_valueWith_sum {S A ι : Type*} [Fintype S] [DecidableEq S]
    {G : Game S A} (π : Profile G) (s : Finset ι) (d : A → ℝ) (c : ι → ℝ) (w : ι → A → ℝ)
    (h : (fun i => d (π.act i)) = ∑ l ∈ s, c l • fun i => w l (π.act i)) :
    valueWith G d π = ∑ l ∈ s, c l • valueWith G (w l) π := by
  unfold valueWith
  simp_rw [← (tbsg_summable π _).tsum_const_smul (c _)]
  rw [← Summable.tsum_finsetSum (fun l _ => (tbsg_summable π _).const_smul (c l))]
  congr 1
  funext k
  rw [h, Matrix.mulVec_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Matrix.mulVec_smul, smul_comm]

/-- Lemma 3.6 (`modValue_eq_sub`, Proved on the platform). -/
lemma tbsg_modValue_eq_sub {S A : Type*} [Fintype S] [DecidableEq S]
    (G : Game S A) (π' π : Profile G) :
    modValue G π π' = value G π' - value G π := by
  set M := π'.transMat
  have hsum : ∀ w : S → ℝ, Summable fun k : ℕ => G.γ ^ k • (M ^ k).mulVec w :=
    tbsg_summable π'
  set v := value G π
  set u : S → ℝ := fun i => G.γ * M.mulVec v i - v i
  have hd : (fun i => modCost G π (π'.act i)) = (fun i => G.c (π'.act i)) + u := by
    funext i
    simp [modCost, tbsg_src_act, u, M, Profile.transMat, Matrix.mulVec, dotProduct, v]; ring
  have htel : HasSum (fun k : ℕ => G.γ ^ k • (M ^ k).mulVec u) (-v) := by
    refine ((hsum u).hasSum_iff_tendsto_nat).2 ?_
    have hpart : ∀ N, ∑ k ∈ Finset.range N, G.γ ^ k • (M ^ k).mulVec u
        = G.γ ^ N • (M ^ N).mulVec v - v := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [Finset.sum_range_succ, ih]
        have : u = G.γ • M.mulVec v - v := by funext i; simp [u]
        rw [this, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ,
          smul_sub, smul_smul, ← pow_succ]
        abel
    simp_rw [hpart]
    have h0 : Filter.Tendsto (fun N => G.γ ^ N • (M ^ N).mulVec v) Filter.atTop (nhds 0) :=
      (hsum v).tendsto_atTop_zero
    simpa using h0.sub_const v
  unfold modValue valueWith
  rw [hd]
  simp_rw [Matrix.mulVec_add, smul_add]
  rw [(hsum _).tsum_add (hsum u), htel.tsum_eq, sub_eq_add_neg]
  rfl

/-- `d_π = ∑ᵢ d(π(i)) • e_{π(i)}`, where `e_a` is the unit cost of the action `a`. -/
lemma tbsg_cost_decomp {S A : Type*} [Fintype S] [DecidableEq S] [DecidableEq A]
    {G : Game S A} (π : Profile G) (d : A → ℝ) :
    (fun i => d (π.act i)) =
      ∑ l, d (π.act l) • fun i => (fun a => if a = π.act l then (1 : ℝ) else 0) (π.act i) := by
  funext k
  rw [Finset.sum_apply, Finset.sum_eq_single k]
  · simp
  · intro l _ hl
    have : π.act k ≠ π.act l := fun e => hl (by
      have := congrArg G.src e; rw [tbsg_src_act, tbsg_src_act] at this; exact this.symm)
    simp [this]
  · simp

/-- Lemma 3.12 (`sum_value_sub_eq_flux_modCost`). -/
lemma tbsg_sum_value_sub_flux {S A : Type*} [Fintype S] [DecidableEq S] [DecidableEq A]
    (G : Game S A) (π' π : Profile G) :
    ∑ i, (value G π' i - value G π i) = ∑ i, flux G π' i * modCost G π (π'.act i) := by
  have h := tbsg_valueWith_sum π' Finset.univ (modCost G π) (fun l => modCost G π (π'.act l))
    (fun l a => if a = π'.act l then 1 else 0) (tbsg_cost_decomp π' (modCost G π))
  have hv : ∀ j, value G π' j - value G π j = modValue G π π' j := fun j => by
    rw [tbsg_modValue_eq_sub]; rfl
  simp_rw [hv, modValue, h, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.mul_sum, mul_comm]
  rfl

lemma tbsg_mulVec_bounds {S A : Type*} [Fintype S] [DecidableEq S]
    {G : Game S A} (π : Profile G) (v : S → ℝ) (h0 : ∀ j, 0 ≤ v j) (h1 : ∀ j, v j ≤ 1) :
    ∀ j, 0 ≤ π.transMat.mulVec v j ∧ π.transMat.mulVec v j ≤ 1 := by
  intro j
  simp only [Matrix.mulVec, dotProduct, Profile.transMat]
  refine ⟨Finset.sum_nonneg fun k _ => mul_nonneg (G.P_nonneg _ _) (h0 k), ?_⟩
  calc ∑ k, G.P (π.act j) k * v k ≤ ∑ k, G.P (π.act j) k :=
        Finset.sum_le_sum fun k _ => mul_le_of_le_one_right (G.P_nonneg _ _) (h1 k)
    _ = 1 := G.P_sum_one _

lemma tbsg_pow_bounds {S A : Type*} [Fintype S] [DecidableEq S]
    {G : Game S A} (π : Profile G) (v : S → ℝ) (h0 : ∀ j, 0 ≤ v j) (h1 : ∀ j, v j ≤ 1)
    (k : ℕ) : ∀ j, 0 ≤ (π.transMat ^ k).mulVec v j ∧ (π.transMat ^ k).mulVec v j ≤ 1 := by
  induction k with
  | zero => intro j; simp [h0 j, h1 j]
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec]
    exact tbsg_mulVec_bounds π _ (fun j => (ih j).1) (fun j => (ih j).2)

lemma tbsg_pow_one {S A : Type*} [Fintype S] [DecidableEq S]
    {G : Game S A} (π : Profile G) (k : ℕ) :
    (π.transMat ^ k).mulVec (fun _ => (1 : ℝ)) = fun _ => 1 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih]
    funext j
    simp only [Matrix.mulVec, dotProduct, Profile.transMat, mul_one]
    exact G.P_sum_one _

/-- Lemma 3.10 (`flux_sum`, Proved on the platform). -/
lemma tbsg_flux_sum {S A : Type*} [Fintype S] [DecidableEq S] [DecidableEq A]
    (G : Game S A) (π : Profile G) :
    ∑ i, flux G π i = (Fintype.card S : ℝ) / (1 - G.γ) := by
  set v : S → S → ℝ := fun i k => if π.act k = π.act i then 1 else 0 with hv
  have hvsum : ∑ i, v i = fun _ => (1 : ℝ) := by
    funext k
    rw [Finset.sum_apply]
    have : ∀ i, v i k = if k = i then 1 else 0 := by
      intro i
      simp only [hv]
      by_cases h : k = i
      · simp [h]
      · have : π.act k ≠ π.act i := fun e => h (by
          have := congrArg G.src e; rwa [tbsg_src_act, tbsg_src_act] at this)
        simp [this, h]
    simp [this]
  have hsum : ∀ i, Summable fun k : ℕ => G.γ ^ k • (π.transMat ^ k).mulVec (v i) := by
    intro i
    rw [Pi.summable]
    intro j
    have h0 : ∀ j, 0 ≤ v i j := fun j => by simp only [hv]; split_ifs <;> norm_num
    have h1 : ∀ j, v i j ≤ 1 := fun j => by simp only [hv]; split_ifs <;> norm_num
    refine Summable.of_nonneg_of_le (fun k => ?_) (fun k => ?_)
      (summable_geometric_of_lt_one G.γ_pos.le G.γ_lt_one)
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_nonneg (pow_nonneg G.γ_pos.le _) (tbsg_pow_bounds π _ h0 h1 k j).1
    · simp only [Pi.smul_apply, smul_eq_mul]
      exact mul_le_of_le_one_right (pow_nonneg G.γ_pos.le _) (tbsg_pow_bounds π _ h0 h1 k j).2
  have key : ∑ i, valueWith G (fun a => if a = π.act i then 1 else 0) π
      = fun _ => (1 - G.γ)⁻¹ := by
    unfold valueWith
    rw [← Summable.tsum_finsetSum (fun i _ => hsum i)]
    simp_rw [← Finset.smul_sum, ← Matrix.mulVec_sum]
    rw [hvsum]
    simp_rw [tbsg_pow_one]
    rw [(summable_geometric_of_lt_one G.γ_pos.le G.γ_lt_one).tsum_smul_const,
      tsum_geometric_of_lt_one G.γ_pos.le G.γ_lt_one]
    funext j; simp
  unfold flux
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_apply _ _ (fun i => valueWith G (fun a => if a = π.act i then 1 else 0) π)]
  rw [key]
  simp [div_eq_mul_inv]

lemma tbsg_flux_nonneg {S A : Type*} [Fintype S] [DecidableEq S] [DecidableEq A]
    (G : Game S A) (π : Profile G) (i : S) : 0 ≤ flux G π i := by
  unfold flux valueWith
  refine Finset.sum_nonneg fun j _ => ?_
  rw [tsum_apply (tbsg_summable π _)]
  refine tsum_nonneg fun k => ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  refine mul_nonneg (pow_nonneg G.γ_pos.le _) (tbsg_pow_bounds π _ (fun l => ?_) (fun l => ?_) k j).1
  · split_ifs <;> norm_num
  · split_ifs <;> norm_num

theorem solution {S A : Type*} [Fintype S] [DecidableEq S] [Fintype A] [DecidableEq A]
    (G : Game S A) (π'' π : TBSGStrategyIteration.Profile G)
    (hv : TBSGStrategyIteration.value G π ≤ TBSGStrategyIteration.value G π'') (i₀ : S)
    (hmax : ∀ i : S, TBSGStrategyIteration.modCost G π (π''.act i) ≤
      TBSGStrategyIteration.modCost G π (π''.act i₀)) :
    ∑ i, |TBSGStrategyIteration.value G π'' i - TBSGStrategyIteration.value G π i| ≤
      (Fintype.card S : ℝ) / (1 - G.γ) * TBSGStrategyIteration.modCost G π (π''.act i₀) := by
  have habs : ∀ i, |value G π'' i - value G π i| = value G π'' i - value G π i :=
    fun i => abs_of_nonneg (sub_nonneg.2 (hv i))
  simp_rw [habs]
  rw [tbsg_sum_value_sub_flux, ← tbsg_flux_sum G π'', Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ =>
    mul_le_mul_of_nonneg_left (hmax i) (tbsg_flux_nonneg G π'' i)
