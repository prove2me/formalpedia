-- Prove2me | solution 1 for Auto.kernelSequenceSeminorm_add_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:05:58.206639+00:00
-- url     : https://prove2.me/submissions/45642336-77ed-4490-98fe-3606c78ab4b8

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4c.hex_09.Thm_Auto_aux_prismForm_finset_sum
public import Theorems.hex_81.hex_aa.Thm_Auto_aux_memW0_add


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n k : Nat} (hk : 1 <= k) (hkn : k <= n)
    (M N : KernelSequence k) (hM : MemKernelSequence k M) (hN : MemKernelSequence k N) :
    kernelSequenceSeminorm n k hk hkn (fun j y => M j y + N j y) <=
      kernelSequenceSeminorm n k hk hkn M + kernelSequenceSeminorm n k hk hkn N := by
  classical
  unfold kernelSequenceSeminorm
  refine iSup_le fun J => ?_
  refine iSup_le fun F => ?_
  have hprism_add (A B : MKernel k) (hA : MemW0 A) (hB : MemW0 B) :
      prismForm n k hk hkn (fun y => A y + B y) (fun i => F.1 i) =
        prismForm n k hk hkn A (fun i => F.1 i) +
          prismForm n k hk hkn B (fun i => F.1 i) := by
    simpa [Fin.sum_univ_two] using
      (aux_prismForm_finset_sum hk hkn (Finset.univ : Finset (Fin 2))
        (fun q => if q = 0 then A else B)
        (by
          intro q hq
          fin_cases q <;> simp_all)
        F.1)
  have hMlin :
      prismForm n k hk hkn
          (fun y => Finset.sum (Finset.range J.1) (fun j => M (j : Int) y))
          (fun i => F.1 i) =
        Finset.sum (Finset.range J.1) (fun j =>
          prismForm n k hk hkn (M (j : Int)) (fun i => F.1 i)) := by
    simpa using
      (aux_prismForm_finset_sum hk hkn (Finset.range J.1)
        (fun j : Nat => M (j : Int))
        (by
          intro j hj
          exact hM (j : Int)) F.1)
  have hNlin :
      prismForm n k hk hkn
          (fun y => Finset.sum (Finset.range J.1) (fun j => N (j : Int) y))
          (fun i => F.1 i) =
        Finset.sum (Finset.range J.1) (fun j =>
          prismForm n k hk hkn (N (j : Int)) (fun i => F.1 i)) := by
    simpa using
      (aux_prismForm_finset_sum hk hkn (Finset.range J.1)
        (fun j : Nat => N (j : Int))
        (by
          intro j hj
          exact hN (j : Int)) F.1)
  have hAddlin :
      prismForm n k hk hkn
          (fun y => Finset.sum (Finset.range J.1) (fun j =>
            M (j : Int) y + N (j : Int) y))
          (fun i => F.1 i) =
        Finset.sum (Finset.range J.1) (fun j =>
          prismForm n k hk hkn (fun y => M (j : Int) y + N (j : Int) y)
            (fun i => F.1 i)) := by
    simpa using
      (aux_prismForm_finset_sum hk hkn (Finset.range J.1)
        (fun j : Nat => fun y => M (j : Int) y + N (j : Int) y)
        (by
          intro j hj
          exact aux_memW0_add (hM (j : Int)) (hN (j : Int))) F.1)
  have hform :
      prismForm n k hk hkn
          (fun y => Finset.sum (Finset.range J.1) (fun j =>
            M (j : Int) y + N (j : Int) y))
          (fun i => F.1 i) =
        prismForm n k hk hkn
          (fun y => Finset.sum (Finset.range J.1) (fun j => M (j : Int) y))
          (fun i => F.1 i) +
        prismForm n k hk hkn
          (fun y => Finset.sum (Finset.range J.1) (fun j => N (j : Int) y))
          (fun i => F.1 i) := by
    calc
      _ = Finset.sum (Finset.range J.1) (fun j =>
          prismForm n k hk hkn (fun y => M (j : Int) y + N (j : Int) y)
            (fun i => F.1 i)) := hAddlin
      _ = Finset.sum (Finset.range J.1) (fun j =>
          prismForm n k hk hkn (M (j : Int)) (fun i => F.1 i) +
            prismForm n k hk hkn (N (j : Int)) (fun i => F.1 i)) := by
        apply Finset.sum_congr rfl
        intro j hj
        exact hprism_add (M (j : Int)) (N (j : Int)) (hM (j : Int)) (hN (j : Int))
      _ = Finset.sum (Finset.range J.1) (fun j =>
          prismForm n k hk hkn (M (j : Int)) (fun i => F.1 i)) +
          Finset.sum (Finset.range J.1) (fun j =>
            prismForm n k hk hkn (N (j : Int)) (fun i => F.1 i)) :=
        Finset.sum_add_distrib
      _ = _ := by rw [← hMlin, ← hNlin]
  rw [hform]
  let w : Real := min 1
    (Real.rpow (J.1 : Real) (-1 + (2 : Real) ^ ((k : Int) - (n : Int) + 1)))
  let a : Real := prismForm n k hk hkn
    (fun y => Finset.sum (Finset.range J.1) (fun j => M (j : Int) y)) (fun i => F.1 i)
  let b : Real := prismForm n k hk hkn
    (fun y => Finset.sum (Finset.range J.1) (fun j => N (j : Int) y)) (fun i => F.1 i)
  change ENNReal.ofReal (w * |a + b|) <= _
  have hw : 0 <= w := by
    dsimp [w]
    exact le_min zero_le_one (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hMbound : ENNReal.ofReal (w * |a|) <= kernelSequenceSeminorm n k hk hkn M := by
    unfold kernelSequenceSeminorm
    exact le_iSup_of_le J (le_iSup_of_le F le_rfl)
  have hNbound : ENNReal.ofReal (w * |b|) <= kernelSequenceSeminorm n k hk hkn N := by
    unfold kernelSequenceSeminorm
    exact le_iSup_of_le J (le_iSup_of_le F le_rfl)
  have htriangle : ENNReal.ofReal (w * |a + b|) <= ENNReal.ofReal (w * (|a| + |b|)) :=
    ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (abs_add_le _ _) hw)
  have hsplit : ENNReal.ofReal (w * (|a| + |b|)) =
      ENNReal.ofReal (w * |a|) + ENNReal.ofReal (w * |b|) := by
    rw [mul_add]
    exact ENNReal.ofReal_add
      (mul_nonneg hw (abs_nonneg _)) (mul_nonneg hw (abs_nonneg _))
  exact htriangle.trans (hsplit.le.trans (add_le_add hMbound hNbound))
end Auto
