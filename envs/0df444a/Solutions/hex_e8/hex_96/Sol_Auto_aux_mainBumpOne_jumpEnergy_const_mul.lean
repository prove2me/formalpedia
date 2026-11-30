-- Prove2me | solution 1 for Auto.aux_mainBumpOne_jumpEnergy_const_mul
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:29:06.716694+00:00
-- url     : https://prove2.me/submissions/7a0dc267-b1b2-4bf6-ab2a-ad91cf3e66ca

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_da.hex_fa.Thm_Auto_aux_mainBumpOneLongOne_twistedAverageAtScale_const_mul
public import Theorems.hex_14.hex_c8.Thm_Auto_aux_mainBumpOneLongOne_eLpNorm_sq_const_mul

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (c : ℝ) (hc : 0 ≤ c)
    (chi : ℝ → ℝ)
    (f : Fin n → SchwartzMap (EuclideanSpace ℝ (Fin n)) ℝ)
    (J : ℕ) (t : aux_scaleChain J) :
    aux_jumpEnergy (fun x => c * chi x) f J t =
      ENNReal.ofReal (c ^ 2) * aux_jumpEnergy chi f J t := by
  unfold aux_jumpEnergy twistedJumpEnergy
  calc
    (∑ j : Fin J,
      eLpNorm
        (fun x ↦ twistedAverageAtScale (t.1 j.succ) (fun u => c * chi u)
              (fun i y ↦ f i y) x -
            twistedAverageAtScale (t.1 j.castSucc) (fun u => c * chi u)
              (fun i y ↦ f i y) x)
        2 volume ^ 2) =
      ∑ j : Fin J, ENNReal.ofReal (c ^ 2) *
        eLpNorm
          (fun x ↦ twistedAverageAtScale (t.1 j.succ) chi
                (fun i y ↦ f i y) x -
              twistedAverageAtScale (t.1 j.castSucc) chi
                (fun i y ↦ f i y) x)
          2 volume ^ 2 := by
        apply Finset.sum_congr rfl
        intro j hj
        have hpoint :
            (fun x ↦ twistedAverageAtScale (t.1 j.succ) (fun u => c * chi u)
                  (fun i y ↦ f i y) x -
                twistedAverageAtScale (t.1 j.castSucc) (fun u => c * chi u)
                  (fun i y ↦ f i y) x) =
              fun x ↦ c * (twistedAverageAtScale (t.1 j.succ) chi
                    (fun i y ↦ f i y) x -
                  twistedAverageAtScale (t.1 j.castSucc) chi
                    (fun i y ↦ f i y) x) := by
              funext x
              rw [aux_mainBumpOneLongOne_twistedAverageAtScale_const_mul,
                aux_mainBumpOneLongOne_twistedAverageAtScale_const_mul]
              ring
        rw [hpoint]
        exact aux_mainBumpOneLongOne_eLpNorm_sq_const_mul c hc _ volume
    _ = ENNReal.ofReal (c ^ 2) *
        (∑ j : Fin J,
          eLpNorm
            (fun x ↦ twistedAverageAtScale (t.1 j.succ) chi
                  (fun i y ↦ f i y) x -
                twistedAverageAtScale (t.1 j.castSucc) chi
                  (fun i y ↦ f i y) x)
            2 volume ^ 2) := by
          rw [Finset.mul_sum]
end Auto
