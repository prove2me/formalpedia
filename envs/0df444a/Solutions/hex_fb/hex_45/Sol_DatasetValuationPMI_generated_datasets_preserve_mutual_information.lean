-- Prove2me | solution 1 for DatasetValuationPMI.generated_datasets_preserve_mutual_information
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T02:50:15.140903+00:00
-- url     : https://prove2.me/submissions/f8e7517c-efaa-4d95-bfa1-a0caed20e324

import Definitions.hex_6b.hex_ca.Def_DatasetValuationPMI_GeneratedDataset
open DatasetValuationPMI Finset

private lemma collapse {A X : Type*} [Fintype A] [Fintype X]
    (C : FiniteChannel A X) (r : X → A) (hr : ∀ a x, 0 < C.prob a x → r x = a)
    (x : X) (f : A → ℝ) : ∑ a, f a * C.prob a x = f (r x) * C.prob (r x) x := by
  rw [sum_eq_single (r x)]
  · intro a _ ha
    have h : C.prob a x = 0 := le_antisymm (not_lt.mp (fun hp => ha (hr a x hp).symm))
      (C.nonnegative a x)
    rw [h,mul_zero]
  · simp

private lemma reorder {A B X Y : Type*} [Fintype A] [Fintype B] [Fintype X] [Fintype Y]
    (f : A → B → ℝ) (C : FiniteChannel A X) (D : FiniteChannel B Y) :
    (∑ x, ∑ y, ∑ a, ∑ b, f a b * C.prob a x * D.prob b y) = ∑ a, ∑ b, f a b := by
  calc
    _ = ∑ x, ∑ a, ∑ b, f a b * C.prob a x := by
      apply sum_congr rfl
      intro x _
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      simp_rw [← mul_sum,D.sum_eq_one,mul_one]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro a _
      rw [sum_comm]
      simp_rw [← mul_sum,C.sum_eq_one,mul_one]

private noncomputable def info (p x y : ℝ) : ℝ := if p=0 then 0 else p * Real.log (p / (x*y))

private lemma scale (p x y a b : ℝ) : info (p*a*b) (x*a) (y*b) = info p x y * a * b := by
  unfold info
  by_cases ha : a=0
  · simp [ha]
  by_cases hb : b=0
  · simp [hb]
  by_cases hp : p=0
  · simp [hp]
  rw [if_neg (mul_ne_zero (mul_ne_zero hp ha) hb), if_neg hp,
    mul_assoc p a b, mul_mul_mul_comm x a y b, mul_div_mul_right _ _ (mul_ne_zero ha hb)]
  ring

theorem solution
    {RD RT D T : Type*} [Fintype RD] [Fintype RT] [Fintype D] [Fintype T]
    [Nonempty RD] [Nonempty RT] [Nonempty D] [Nonempty T]
    (B : GeneratedDatasetBenchmark RD RT D T) :
    finiteMutualInformation (generatedDatasetJoint B) =
      finiteMutualInformation (latentProportionJoint B) := by
  let P := latentProportionJoint B
  let Q := generatedDatasetJoint B
  let F (r : RD) (s : RT) := info (P r s) (finiteMarginalLeft P r) (finiteMarginalRight P s)
  have cond (d : D) (t : T) (f : RD → RT → ℝ) :
      (∑ r, ∑ s, f r s * B.generateD.prob r d * B.generateT.prob s t) =
      f (B.recoverD d) (B.recoverT t) * B.generateD.prob (B.recoverD d) d *
        B.generateT.prob (B.recoverT t) t := by
    calc
      _ = ∑ r, (f r (B.recoverT t) * B.generateD.prob r d) * B.generateT.prob (B.recoverT t) t := by
        apply sum_congr rfl
        intro r _
        exact collapse B.generateT B.recoverT B.recoverT_of_positive t (fun s => f r s * B.generateD.prob r d)
      _ = _ := by
        rw [← sum_mul, collapse B.generateD B.recoverD B.recoverD_of_positive d (fun r => f r (B.recoverT t))]
  have left (d : D) : finiteMarginalLeft Q d =
      finiteMarginalLeft P (B.recoverD d) * B.generateD.prob (B.recoverD d) d := by
    rw [← collapse B.generateD B.recoverD B.recoverD_of_positive d (finiteMarginalLeft P)]
    unfold finiteMarginalLeft Q generatedDatasetJoint P latentProportionJoint
    rw [sum_comm]
    apply sum_congr rfl
    intro r _
    rw [sum_comm,sum_mul]
    simp_rw [← mul_sum,B.generateT.sum_eq_one,mul_one]
  have right (t : T) : finiteMarginalRight Q t =
      finiteMarginalRight P (B.recoverT t) * B.generateT.prob (B.recoverT t) t := by
    rw [← collapse B.generateT B.recoverT B.recoverT_of_positive t (finiteMarginalRight P)]
    unfold finiteMarginalRight Q generatedDatasetJoint P latentProportionJoint
    simp_rw [sum_mul]
    rw [sum_comm, sum_comm (s:=univ) (t:=univ) (f:=fun s r => B.latentJoint (r,s)*B.generateT.prob s t)]
    apply sum_congr rfl
    intro r _
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    rw [← sum_mul,← mul_sum,B.generateD.sum_eq_one,mul_one]
  change (∑ d, ∑ t, info (Q d t) (finiteMarginalLeft Q d) (finiteMarginalRight Q t)) = ∑ r, ∑ s, F r s
  rw [← reorder F B.generateD B.generateT]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro t _
  rw [left,right,show Q d t = _ from cond d t P,scale,cond]
