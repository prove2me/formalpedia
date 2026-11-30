-- Prove2me | Theorems.hex_2f.hex_bc.Thm_Auto_aux_leftBumpOneShort_zero_energy_sum
-- name    : Auto.aux_leftBumpOneShort_zero_energy_sum
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T23:37:09.258656+00:00
-- url     : https://prove2.me/theorems/2fbc0a15-6ee3-5084-b6b2-ccd304880971
-- title:
--   Auto: aux left Bump One Short zero energy sum
-- statement:
--   The Auto construction uses the aux left Bump One Short zero energy sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6624-L6641
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L6624-L6641

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section

theorem Auto.aux_leftBumpOneShort_zero_energy_sum
    {d J : ℕ} (c : ℝ) (hc : 0 < c) (psi : SchwartzMap ℝ ℝ)
    (hzero : (fun v : RealPlane => c * integralFctKernel (fun x => psi x)
      (WithLp.toLp 2 ![v.1, v.2])) = 0)
    (a : ℤ → ℝ) (f : ReductionNormalizedTuple (d + 1))
    (P : ℝ) (E : Fin J → ℝ≥0∞)
    (henergy : ∀ j : Fin J,
      E j = ENNReal.ofReal
        (prismForm (d + 1) 1 (by omega) (by omega)
          (aux_leftBumpOneShort_integralM (a (j : ℤ)) psi)
          (fun i x =>
            Auto.aux_aToLambda.transformedFunctions f.1 i x))) :
    ∑ j : Fin J, ENNReal.ofReal P * E j = 0 := by sorry
