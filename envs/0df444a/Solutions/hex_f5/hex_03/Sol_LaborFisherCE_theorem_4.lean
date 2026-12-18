-- Prove2me | solution 1 for LaborFisherCE.theorem_4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T20:58:09.668046+00:00
-- url     : https://prove2.me/submissions/396a77f0-6265-4ec5-ae78-a4e3252f1dad

import Theorems.hex_8a.hex_2f.Thm_LP_strong_duality_matrix
import Theorems.hex_b2.hex_86.Thm_LaborFisherCE_proposition_1
import Theorems.hex_27.hex_f6.Thm_LaborFisherCE_proposition_2
import Definitions.hex_3f.hex_8d.Def_LaborFisherCE_LaborMarketLP
open LaborFisherCE Finset Matrix

private abbrev Row (n m k : ℕ) := (Fin n × Fin k) ⊕ (Fin m × Fin k)
private abbrev Col (n m k : ℕ) := Fin n ⊕ Fin m ⊕ Fin k

private noncomputable def mat {n m k} (M : LinearMarket n m k) : Matrix (Row n m k) (Col n m k) ℝ
  | .inl (i,l), c => if 0 < M.v i l then
      (if c = .inl i then 1 else 0) - (if c = .inr (.inr l) then 1 else 0) else 0
  | .inr (j,l), c => (if c = .inr (.inr l) then 1 else 0) - (if c = .inr (.inl j) then 1 else 0)

private noncomputable def rhs {n m k} (M : LinearMarket n m k) : Row n m k → ℝ :=
  Sum.elim (Function.uncurry M.userCost) (Function.uncurry M.workerCost)
private def obj {n m k} (M : LinearMarket n m k) : Col n m k → ℝ :=
  Sum.elim M.B (Sum.elim (-M.E) 0)
private def pack {n m k} (p : Fin k → ℝ) (b : Fin n → ℝ) (a : Fin m → ℝ) : Col n m k → ℝ :=
  Sum.elim b (Sum.elim a p)
private noncomputable def mask {n m k} (M : LinearMarket n m k) (w : Row n m k → ℝ) (i l) :=
  if 0 < M.v i l then w (.inl (i,l)) else 0
private def earn {n m k} (w : Row n m k → ℝ) (j l) := w (.inr (j,l))

private lemma dual_enc {n m k} (M : LinearMarket n m k) (v : Col n m k → ℝ) :
    mat M *ᵥ v ≤ rhs M ↔ M.LP6Feasible (fun l => v (.inr (.inr l))) (fun i => v (.inl i))
      (fun j => v (.inr (.inl j))) := by
  classical
  have h₁ (i l) : (mat M *ᵥ v) (.inl (i,l)) =
      if 0 < M.v i l then v (.inl i) - v (.inr (.inr l)) else 0 := by
    by_cases h : 0 < M.v i l <;> simp [mulVec, dotProduct,mat,h,sub_mul,sum_sub_distrib,ite_mul]
  have h₂ (j l) : (mat M *ᵥ v) (.inr (j,l)) = v (.inr (.inr l)) - v (.inr (.inl j)) := by
    simp [mulVec,dotProduct,mat,sub_mul,sum_sub_distrib,ite_mul]
  constructor
  · intro h
    constructor
    · intro i l hv
      have := h (.inl (i,l))
      simpa [h₁,rhs,LinearMarket.userCost,hv] using (show _ from this) <;> linarith
    · intro j l
      have hh := h (.inr (j,l))
      simpa [h₂,rhs,LinearMarket.workerCost,sub_le_iff_le_add] using hh
  · rintro ⟨hu,hw⟩ (⟨i,l⟩ | ⟨j,l⟩)
    · by_cases h : 0 < M.v i l <;> simp [h₁,h,rhs,LinearMarket.userCost]
      linarith [hu i l h]
    · simpa [h₂,rhs,LinearMarket.workerCost,sub_le_iff_le_add] using hw j l

private lemma prim_enc {n m k} (M : LinearMarket n m k) (w : Row n m k → ℝ) (hw : 0 ≤ w) :
    (mat M)ᵀ *ᵥ w = obj M ↔ M.LPFeasible (mask M w) (earn w) := by
  classical
  have f (i) : ((mat M)ᵀ *ᵥ w) (.inl i) = ∑ l, mask M w i l := by
    have sw (x : Fin n) (t : Fin k) :
        (if 0 < M.v x t then (if i = x then w (.inl (x,t)) else 0) else 0) =
        if i = x then mask M w x t else 0 := by by_cases H : i = x <;> simp [H,mask]
    simp [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,mat,ite_mul,sw]
  have g (j) : ((mat M)ᵀ *ᵥ w) (.inr (.inl j)) = -∑ l, earn w j l := by
    simp [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,mat,earn,ite_mul,
      Finset.sum_ite_irrel]
    rw [sum_comm]
    simp
  have h (l) : ((mat M)ᵀ *ᵥ w) (.inr (.inr l)) = (∑ j, earn w j l) - ∑ i, mask M w i l := by
    have sw (x : Fin n) (t : Fin k) :
        (if 0 < M.v x t then -(if l = t then w (.inl (x,t)) else 0) else 0) =
        if l = t then -(mask M w x t) else 0 := by by_cases H : l = t <;> by_cases V : 0 < M.v x t <;> simp [H,V,mask]
    simp [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,mat,earn,ite_mul,sw,sub_eq_add_neg,add_comm]
  constructor
  · intro e
    refine ⟨fun i l => ?_,fun i l hh => ?_,fun j l => hw _,?_,?_,?_⟩
    · unfold mask
      split <;> first | exact hw _ | exact le_rfl
    · exact if_neg hh
    · intro i
      simpa [f,obj] using congrFun e (.inl i)
    · intro j
      simpa [g,obj] using congrFun e (.inr (.inl j))
    · intro l
      have hh := congrFun e (.inr (.inr l))
      simp [h,obj] at hh
      linarith
  · rintro ⟨_,_,_,hb,he,hc⟩
    funext c
    rcases c with i | (j | l)
    · simpa [f,obj] using hb i
    · simp [g,obj,he]
    · simp [h,obj,hc]

private def flow {n m k} (b : Fin n → Fin k → ℝ) (e : Fin m → Fin k → ℝ) : Row n m k → ℝ :=
  Sum.elim (Function.uncurry b) (Function.uncurry e)

private lemma encode {n m k} {M : LinearMarket n m k} {b e} (hf : M.LPFeasible b e) :
    0 ≤ flow b e ∧ (mat M)ᵀ *ᵥ flow b e = obj M := by
  have hw : 0 ≤ flow b e := by
    rintro (⟨i,l⟩ | ⟨j,l⟩)
    · exact hf.1 i l
    · exact hf.2.2.1 j l
  refine ⟨hw,(prim_enc M _ hw).2 ?_⟩
  have h : mask M (flow b e) = b := by
    funext i l
    by_cases hv : 0 < M.v i l
    · simp [mask,hv,flow]
    · simp [mask,hv,hf.2.1 i l hv]
  rwa [h]

private lemma dual_val {n m k} (M : LinearMarket n m k) (v : Col n m k → ℝ) :
    obj M ⬝ᵥ v = M.LP6Objective (fun i => v (.inl i)) (fun j => v (.inr (.inl j))) := by
  simp [dotProduct,obj,Fintype.sum_sum_type,LinearMarket.LP6Objective,sub_eq_add_neg]

private lemma primal_val {n m k} (M : LinearMarket n m k) (w : Row n m k → ℝ) :
    rhs M ⬝ᵥ w = flowCost M.userCost M.workerCost (mask M w) (earn w) := by
  have h (i l) : M.userCost i l * mask M w i l = M.userCost i l * w (.inl (i,l)) := by
    by_cases hv : 0 < M.v i l <;> simp [LinearMarket.userCost,hv,mask]
  simp [dotProduct,rhs,Fintype.sum_sum_type,Fintype.sum_prod_type,flowCost,earn,h]

private lemma point_cost {n m k} (M : LinearMarket n m k) (b e) :
    rhs M ⬝ᵥ flow b e = flowCost M.userCost M.workerCost b e := by
  simp [dotProduct,rhs,flow,Fintype.sum_sum_type,Fintype.sum_prod_type,flowCost]

private lemma pairing {n m k} {M : LinearMarket n m k} {w : Row n m k → ℝ}
    (he : (mat M)ᵀ *ᵥ w = obj M) (v : Col n m k → ℝ) :
    (mat M *ᵥ v) ⬝ᵥ w = obj M ⬝ᵥ v := by
  rw [← he, dotProduct_comm _ v, dotProduct_transpose_mulVec, dotProduct_comm]

private lemma weak {n m k} {M : LinearMarket n m k} {b e pt bt at'} (hf : M.LPFeasible b e)
    (hd : M.LP6Feasible pt bt at') : M.LP6Objective bt at' ≤ flowCost M.userCost M.workerCost b e := by
  let v := pack pt bt at'
  obtain ⟨hn,he⟩ := encode hf
  have h := (dual_enc M v).2 hd
  change M.LP6Objective (fun i => v (.inl i)) (fun j => v (.inr (.inl j))) ≤ _
  rw [← dual_val, ← pairing he, ← point_cost]
  exact sum_le_sum fun r _ => mul_le_mul_of_nonneg_right (h r) (hn r)

private lemma optimal_eq {n m k} {M : LinearMarket n m k} {b e pt bt at'} (hf : M.LPOptimal b e)
    (hd : M.LP6Optimal pt bt at') : M.LP6Objective bt at' = flowCost M.userCost M.workerCost b e := by
  obtain ⟨hn,he⟩ := encode hf.1
  have h := (dual_enc M (pack pt bt at')).2 hd.1
  obtain ⟨v,w,hv,hw,he',eqv,_⟩ := LP.strong_duality_matrix (mat M) (rhs M) (obj M)
    ⟨_,h⟩ ⟨_,hn,he⟩
  rw [dual_val,primal_val] at eqv
  exact le_antisymm (weak hf.1 hd.1) ((hf.2 _ _ ((prim_enc M w hw).1 he')).trans
    (eqv.ge.trans (hd.2 _ _ _ ((dual_enc M v).1 hv))))

private lemma tight_iff {n m k} {M : LinearMarket n m k} {b e pt bt at'} (hf : M.LPFeasible b e)
    (hd : M.LP6Feasible pt bt at') :
    M.LP6Objective bt at' = flowCost M.userCost M.workerCost b e ↔
    (∀ i l, 0 < b i l → Real.log (M.v i l) + bt i = pt l) ∧
    (∀ j l, 0 < e j l → pt l = Real.log (M.c j l) + at' j) := by
  classical
  let v := pack pt bt at'
  obtain ⟨hn,he⟩ := encode hf
  have h := (dual_enc M v).2 hd
  change (M.LP6Objective (fun i => v (.inl i)) (fun j => v (.inr (.inl j))) = _) ↔ _
  rw [← dual_val,← pairing he, ← point_cost]
  unfold dotProduct
  rw [sum_eq_sum_iff_of_le (fun r _ => mul_le_mul_of_nonneg_right (h r) (hn r))]
  have hu (i l) : (mat M *ᵥ v) (.inl (i,l)) = if 0 < M.v i l then bt i - pt l else 0 := by
    by_cases H : 0 < M.v i l <;> simp [mulVec,dotProduct,mat,H,sub_mul,sum_sub_distrib,ite_mul,v,pack]
  have hw (j l) : (mat M *ᵥ v) (.inr (j,l)) = pt l - at' j := by
    simp [mulVec,dotProduct,mat,sub_mul,sum_sub_distrib,ite_mul,v,pack]
  have pos (i l) (hb : 0 < b i l) : 0 < M.v i l := by
    by_contra hv
    exact hb.ne' (hf.2.1 i l hv)
  constructor
  · intro H
    constructor
    · intro i l hb
      have H' := H (.inl (i,l)) (mem_univ _)
      simp [hu,pos i l hb,rhs,flow,LinearMarket.userCost,hb.ne'] at H'
      rw [← neg_mul] at H'
      have := mul_right_cancel₀ hb.ne' H'
      linarith
    · intro j l hj
      have H' := H (.inr (j,l)) (mem_univ _)
      simp [hw,rhs,flow,LinearMarket.workerCost,hj.ne'] at H'
      linarith
  · rintro ⟨H,K⟩ (⟨i,l⟩ | ⟨j,l⟩) _
    · rcases (hf.1 i l).eq_or_lt with h0 | hb
      · simp [flow,← h0]
      have h' : bt i - pt l = -Real.log (M.v i l) := by linarith [H i l hb]
      simp [hu,pos i l hb,rhs,LinearMarket.userCost,h']
    · rcases (hf.2.2.1 j l).eq_or_lt with h0 | hj
      · simp [flow,← h0]
      simp [hw,K j l hj,rhs,LinearMarket.workerCost]

private lemma to_ce {n m k} {M : LinearMarket n m k} (hM : M.Standing) (hA : M.Assumption1)
    {b e pt bt at'} (hf : M.LPOptimal b e) (hd : M.LP6Optimal pt bt at') :
    M.IsCE (fun l => Real.exp (pt l)) (fun i l => b i l / Real.exp (pt l))
        (fun j l => e j l / Real.exp (pt l)) := by
  obtain ⟨hu,hw⟩ := (tight_iff hf.1 hd.1).1 (optimal_eq hf hd)
  obtain ⟨hb,hz,he,hB,hE,hclear⟩ := hf.1
  let p := fun l => Real.exp (pt l)
  have hp (l) : 0 < p l := Real.exp_pos _
  have vu (i l) : M.v i l * Real.exp (bt i) ≤ p l := by
    by_cases h : 0 < M.v i l
    · simpa [p,Real.exp_add,Real.exp_log h] using Real.exp_le_exp.mpr (hd.1.1 i l h)
    · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_gt h) (Real.exp_pos _).le).trans (hp l).le
  have cw (j l) : p l ≤ M.c j l * Real.exp (at' j) := by
    simpa [p,Real.exp_add,Real.exp_log (hA.2.1 j l)] using Real.exp_le_exp.mpr (hd.1.2 j l)
  refine ⟨fun l => (hp l).le,?_,?_,?_⟩
  · intro i
    have budget : cost p (fun l => b i l / p l) = M.B i := by simp [cost,mul_div_cancel₀ _ (hp _).ne',hB]
    refine ⟨⟨fun l => div_nonneg (hb i l) (hp l).le,budget.le⟩,?_⟩
    intro z hz'
    change linFun (M.v i) z ≤ linFun (M.v i) _
    apply le_of_mul_le_mul_right (a := Real.exp (bt i)) _ (Real.exp_pos _)
    calc
      _ ≤ cost p z := by
        unfold linFun cost
        rw [sum_mul]
        exact sum_le_sum fun l _ => by simpa [mul_right_comm] using mul_le_mul_of_nonneg_right (vu i l) (hz'.1 l)
      _ ≤ M.B i := hz'.2
      _ = _ := by
        rw [← hB i,linFun,sum_mul]
        apply sum_congr rfl
        intro l _
        rcases (hb i l).eq_or_lt with h0 | hpos
        · simp [← h0]
        have hv : 0 < M.v i l := by
          by_contra hn
          exact hpos.ne' (hz i l hn)
        have H : M.v i l * Real.exp (bt i) = p l := by
          simpa [p, Real.exp_add,Real.exp_log hv] using congrArg Real.exp (hu i l hpos)
        change _ = M.v i l * (b i l / p l) * Real.exp (bt i)
        rw [mul_right_comm, H, mul_div_cancel₀ _ (hp l).ne']
  · intro j
    have budget : cost p (fun l => e j l / p l) = M.E j := by simp [cost,mul_div_cancel₀ _ (hp _).ne',hE]
    refine ⟨⟨fun l => div_nonneg (he j l) (hp l).le,budget.ge⟩,?_⟩
    intro z hz'
    change linFun (M.c j) _ ≤ linFun (M.c j) z
    apply le_of_mul_le_mul_right (a := Real.exp (at' j)) _ (Real.exp_pos _)
    calc
      _ = M.E j := by
        rw [← hE j,linFun,sum_mul]
        apply sum_congr rfl
        intro l _
        rcases (he j l).eq_or_lt with h0 | hpos
        · simp [← h0]
        have H : p l = M.c j l * Real.exp (at' j) := by
          simpa [p,Real.exp_add,Real.exp_log (hA.2.1 j l)] using congrArg Real.exp (hw j l hpos)
        change M.c j l * (e j l / p l) * Real.exp (at' j) = _
        rw [mul_right_comm, ← H, mul_div_cancel₀ _ (hp l).ne']
      _ ≤ cost p z := hz'.2
      _ ≤ _ := by
        unfold linFun cost
        rw [sum_mul]
        exact sum_le_sum fun l _ => by simpa [mul_right_comm] using mul_le_mul_of_nonneg_right (cw j l) (hz'.1 l)
  · intro l
    simp_rw [← sum_div,hclear]

private lemma from_ce {n m k} (M : LinearMarket n m k) (hM : M.Standing) (hA : M.Assumption1)
    (p x y) (hCE : M.IsCE p x y) :
    M.LPOptimal (fun i l => p l * x i l) (fun j l => p l * y j l) ∧
      ∃ bt at', M.LP6Optimal (fun l => Real.log (p l)) bt at' := by
  classical
  obtain ⟨hp,hB,hE⟩ := proposition_2 M hM hA p x y hCE
  obtain ⟨hmb,hmp⟩ := proposition_1 M hM hA p x y hCE
  obtain ⟨_,hx,hy,hc⟩ := hCE
  haveI : NeZero k := ⟨hM.1.2.2.1.ne'⟩
  obtain ⟨r,hr⟩ : ∃ r : Fin n → Fin k, ∀ i l, M.v i l / p l ≤ M.v i (r i) / p (r i) := by
    have H (i : Fin n) := exists_max_image univ (fun l => M.v i l / p l) univ_nonempty
    choose r _ hr using H
    exact ⟨r,fun i l => hr i l (mem_univ _)⟩
  obtain ⟨t,ht⟩ : ∃ t : Fin m → Fin k, ∀ j l, M.c j (t j) / p (t j) ≤ M.c j l / p l := by
    have H (j : Fin m) := exists_min_image univ (fun l => M.c j l / p l) univ_nonempty
    choose t _ ht using H
    exact ⟨t,fun j l => ht j l (mem_univ _)⟩
  have hrpos (i) : 0 < M.v i (r i) / p (r i) := by
    obtain ⟨l,hl⟩ := hA.2.2 i
    exact (div_pos hl (hp l)).trans_le (hr i l)
  have vb (i l) (hh : 0 < x i l) : 0 < M.v i l := by
    have H := (hrpos i).trans_le (hmb i l hh (r i))
    exact (div_pos_iff_of_pos_right (hp l)).1 H
  let b := fun i l => p l * x i l
  let e := fun j l => p l * y j l
  have hf : M.LPFeasible b e := by
    refine ⟨fun i l => mul_nonneg (hp l).le ((hx i).1.1 l),?_,
      fun j l => mul_nonneg (hp l).le ((hy j).1.1 l),hB,hE,?_⟩
    · intro i l hv
      have hh : x i l = 0 := le_antisymm (le_of_not_gt (fun h => hv (vb i l h))) ((hx i).1.1 l)
      simp [b,hh]
    · intro l
      simp [b,e,← mul_sum,hc]
  let bt := fun i => -Real.log (M.v i (r i) / p (r i))
  let at' := fun j => -Real.log (M.c j (t j) / p (t j))
  have hd : M.LP6Feasible (fun l => Real.log (p l)) bt at' := by
    constructor
    · intro i l hv
      have H := Real.log_le_log (div_pos hv (hp l)) (hr i l)
      rw [Real.log_div hv.ne' (hp l).ne'] at H
      dsimp [bt]
      linarith
    · intro j l
      have H := Real.log_le_log (div_pos (hA.2.1 j _) (hp _)) (ht j l)
      rw [Real.log_div (hA.2.1 j l).ne' (hp l).ne'] at H
      dsimp [at']
      linarith
  have heq := (tight_iff hf hd).2 (by
    constructor
    · intro i l hh
      have hx' := (mul_pos_iff_of_pos_left (hp l)).1 hh
      have H := congrArg Real.log (le_antisymm (hr i l) (hmb i l hx' (r i)))
      rw [Real.log_div (vb i l hx').ne' (hp l).ne'] at H
      dsimp [bt]
      linarith
    · intro j l hh
      have hy' := (mul_pos_iff_of_pos_left (hp l)).1 hh
      have H := congrArg Real.log (le_antisymm (hmp j l hy' (t j)) (ht j l))
      rw [Real.log_div (hA.2.1 j l).ne' (hp l).ne'] at H
      dsimp [at']
      linarith)
  exact ⟨⟨hf,fun _ _ hf' => heq ▸ weak hf' hd⟩,bt,at',hd,
    fun _ _ _ hd' => heq.symm ▸ weak hf hd'⟩

theorem solution {n m k : ℕ} (M : LinearMarket n m k) (hM : M.Standing)
    (hA : M.Assumption1) :
    (∀ (b : Fin n → Fin k → ℝ) (e : Fin m → Fin k → ℝ) (pt : Fin k → ℝ) (bt : Fin n → ℝ)
        (at' : Fin m → ℝ),
        M.LPOptimal b e → M.LP6Optimal pt bt at' →
        M.IsCE (fun ℓ => Real.exp (pt ℓ)) (fun i ℓ => b i ℓ / Real.exp (pt ℓ))
          (fun j ℓ => e j ℓ / Real.exp (pt ℓ))) ∧
    ∀ (p : Fin k → ℝ) (x : Fin n → Fin k → ℝ) (y : Fin m → Fin k → ℝ),
      M.IsCE p x y →
        M.LPOptimal (fun i ℓ => p ℓ * x i ℓ) (fun j ℓ => p ℓ * y j ℓ) ∧
        ∃ (bt : Fin n → ℝ) (at' : Fin m → ℝ), M.LP6Optimal (fun ℓ => Real.log (p ℓ)) bt at' :=
  ⟨fun _ _ _ _ _ => to_ce hM hA,from_ce M hM hA⟩
