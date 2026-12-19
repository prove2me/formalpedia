-- Prove2me | solution 1 for DynThreshRD.sparse_forced_returns
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:57:51.641588+00:00
-- url     : https://prove2.me/submissions/35b46457-87a6-4316-b93e-c62d461f7ae4

import Theorems.hex_b2.hex_eb.Thm_DynThreshRD_sparse_path_laws
import Definitions.hex_87.hex_09.Def_DynThreshRD_SparseReturnLaw
open MeasureTheory ProbabilityTheory Filter Finset
open DynThreshRD DynThreshRD.SparseDesign
open scoped ENNReal Topology
noncomputable section
set_option backward.isDefEq.respectTransparency false

private lemma epoch_ge (k : ℕ) : 10 ≤ epoch k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change 10 ≤ 2^(6*epoch k)
    exact (show 10 ≤ 2^4 by decide).trans (Nat.pow_le_pow_right (by decide) (by omega))
private lemma slot_pos (j) : 0 < slot j := by
  classical
  unfold slot
  split_ifs with h
  · obtain ⟨k,hk⟩ := h
    have := epoch_ge k
    omega
  · decide
private lemma ret_spike (t j) : ret t j = if t = slot j then signal j else 0 := rfl

private lemma mretFrom (t : ℕ) (R : Resp) : Measurable (retFrom ⊤ (1/2) R t) := by
  apply Measurable.tsum
  intro k
  simp only [le_top,if_true]
  apply measurable_const.mul
  cases R with
  | Y => exact measurable_snd.snd.comp (measurable_pi_apply _)
  | A =>
    exact (Measurable.of_discrete (f := fun b : Bool => if b then (1:ℝ) else 0)).comp
      (measurable_snd.fst.comp (measurable_pi_apply _))

private lemma mreturns (t) : Measurable (returns t) := (mretFrom t .Y).prodMk (mretFrom t .A)

-- There is precisely one possible nonzero term after the forced period.
private lemma spike_sum (t p : ℕ) (v : ℝ) :
    HasSum (fun k : ℕ => (1/2:ℝ)^k * (if t+k=p then v else 0))
      (if t ≤ p then (1/2:ℝ)^(p-t) * v else 0) := by
  by_cases ht : t ≤ p
  · rw [if_pos ht]
    convert (hasSum_ite_eq (p-t) ((1/2:ℝ)^(p-t)*v)) using 1
    funext k
    by_cases he : t+k=p
    · have hk : k=p-t := by omega
      simp [he,hk,ht]
    · have hk : k≠p-t := by omega
      simp [he,hk,Ne.symm hk]
  · rw [if_neg ht]
    convert (hasSum_zero (α := ℝ) (β := ℕ)) using 1
    funext k; rw [if_neg (by omega),mul_zero]

private lemma forced_calc {t : ℕ} (s : PHist t) (j : ℕ) (z x : EReal) (a : Bool) (y : ℝ)
    (hY : y = (if t=0 then (j:ℝ) else 0) + ret t j) :
    returns t (fill (Fin.snoc s ((z,a,y) : Obs)) j x) = markReturns t j a x := by
  let path := fill (Fin.snoc s ((z,a,y) : Obs)) j x
  have hnow : path (t+1) = (z,a,y) := by simp [path,fill,Fin.snoc]
  have hfut (k : ℕ) : path (t+(k+1)+1) = marked j x (t+(k+1)) := by
    simp [path,fill,show ¬t+(k+1)<t+1 by omega]
  have hsum (R : Resp) (v : ℝ)
      (hs : ∀ k : ℕ, R.at path (t+(k+1)) = (if t+(k+1)=slot j then v else 0)) :
      retFrom ⊤ (1/2) R t path =
        R.at path t + (if t<slot j then (1/2:ℝ)^(slot j-t)*v else 0) := by
    let a' (k : ℕ) := (1/2:ℝ)^k * R.at path (t+k)
    have htail := (spike_sum (t+1) (slot j) v).mul_left (1/2:ℝ)
    have he k : a' (k+1) = (1/2:ℝ)*((1/2:ℝ)^k * (if t+1+k = slot j then v else 0)) := by
      rw [show t+1+k=t+(k+1) by omega]
      simp [a',hs k,pow_succ]; ring
    have ht : HasSum (fun k => a' (k+1)) _ := htail.congr_fun he
    change (∑' k : ℕ, if ((t+k : ℕ):ℕ∞) ≤ ⊤ then a' k else 0) = _
    simp only [le_top,if_true]
    rw [tsum_eq_zero_add' ht.summable,ht.tsum_eq]
    simp only [a',pow_zero,one_mul,Nat.add_zero]
    by_cases h : t < slot j
    · rw [if_pos h,if_pos (show t+1 ≤ slot j from h),show slot j-t = (slot j-(t+1))+1 by omega,pow_succ]
      ring
    · simp [h,show ¬t+1 ≤ slot j from h]
  have ysum := hsum .Y (signal j) (fun k => by
    change (path _).2.2 = _
    rw [hfut]; rfl)
  have asum := hsum .A (bval (thr 0 x)) (fun k => by
    change (if (path _).2.1 then (1:ℝ) else 0) = _
    rw [hfut]; unfold marked
    by_cases he : t+(k+1)=slot j
    · simp [he,bval]
    · simp [he,thr])
  change (retFrom ⊤ _ .Y t path,retFrom ⊤ _ .A t path) = _
  rw [ysum,asum]
  change (Yt path t + _,At path t + _) = _
  unfold Yt At
  rw [hnow]
  unfold markReturns resultY resultA
  simp only [Prod.mk.injEq]
  refine ⟨?_,rfl⟩
  rw [hY,ret_spike]
  rcases lt_trichotomy t (slot j) with h | h | h
  · simp [h,h.ne,h.le]
  · simp [h]
  · simp [h.ne',h.not_gt,h.not_ge]

private lemma msnoc (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) :
    Measurable (fun y : ℝ => (Fin.snoc s ((z,a,y) : Obs) : PHist (t+1))) := by
  apply measurable_pi_lambda
  intro i
  rcases Fin.eq_castSucc_or_eq_last i with ⟨k,rfl⟩ | rfl
  · simp [Fin.snoc_castSucc,measurable_const]
  · simp [Fin.snoc_last]; fun_prop

private lemma mcont (t : ℕ) : Measurable (contLaw model 0 t) := by
  unfold contLaw
  apply (Kernel.traj _ t).measurable.comp
  apply measurable_pi_lambda
  intro i
  unfold liftHist
  split_ifs <;> first | exact measurable_const | exact measurable_pi_apply _

private lemma mmapF (t : ℕ) (j : ℕ) (a : Bool) : Measurable (markReturns t j a) := by
  unfold markReturns resultA
  have hm : Measurable (fun x => bval (thr 0 x)) := (Measurable.of_discrete (f := bval)).comp (measurable_thr 0)
  split_ifs <;> fun_prop

theorem solution (t : ℕ) (s : PHist t) (z : EReal) (a : Bool) :
    (forcedLaw model 0 t s z a).map (returns t) = returnLaw t s a := by
  have hcont := sparse_path_laws.2
  apply Measure.ext_of_lintegral
  intro F mF
  rw [lintegral_map mF (mreturns t)]
  have mCF : Measurable (fun y => contLaw model 0 (t+1) (Fin.snoc s ((z,a,y):Obs))) := ((mcont (t+1)).comp (msnoc t s z a))
  have mFF : Measurable (fun ω => F (returns t ω)) := mF.comp (mreturns t)
  rw [forcedLaw,Measure.lintegral_bind mCF.aemeasurable mFF.aemeasurable]
  cases t with
  | zero =>
    change (∫⁻ y, _ ∂latent) = ∫⁻ x, F x ∂(geom.bind _)
    have mg : Measurable (fun y => ∫⁻ ω, F (returns 0 ω) ∂contLaw model 0 1 (Fin.snoc s (z,a,y))) :=
      (Measure.measurable_lintegral (mF.comp (mreturns 0))).comp mCF
    rw [latent,lintegral_map mg Measurable.of_discrete,
      Measure.lintegral_bind Measurable.of_discrete.aemeasurable mF.aemeasurable]
    apply lintegral_congr; intro j
    rw [hcont]
    have e : ⌊first (Fin.snoc s ((z,a,(j:ℝ)):Obs))⌋₊ = j := by
      change ⌊((Fin.snoc s ((z,a,(j:ℝ)):Obs) : PHist 1) (Fin.last 0)).2.2⌋₊ = _
      rw [Fin.snoc_last]; exact Nat.floor_natCast _
    rw [e,lintegral_map mFF (measurable_fill _ _),
      lintegral_map mF (mmapF _ _ _)]
    apply lintegral_congr
    intro x
    exact congrArg F (forced_calc s j z x a (j:ℝ) (by simp [ret,(slot_pos j).ne]))
  | succ t =>
    let j := ⌊first s⌋₊
    change (∫⁻ y, _ ∂Measure.dirac (ret (t+1) j)) = ∫⁻ x, F x ∂(scheduled j).map (markReturns _ j a)
    rw [lintegral_dirac,hcont]
    have e (y : ℝ) : ⌊first (Fin.snoc s ((z,a,y):Obs))⌋₊ = j := by
      change ⌊((Fin.snoc s ((z,a,y):Obs) : PHist (t+2)) (Fin.castSucc (0:Fin (t+1)))).2.2⌋₊ = _
      rw [Fin.snoc_castSucc]; rfl
    rw [e,lintegral_map mFF (measurable_fill _ _),lintegral_map mF (mmapF _ _ _)]
    apply lintegral_congr
    intro x
    exact congrArg F (forced_calc s j z x a _ (by simp))
