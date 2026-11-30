-- Prove2me | Theorems.hex_27.hex_2c.Thm_Auto_aux_leftBumpOneShort_parameterized_prismIntegrand
-- name    : Auto.aux_leftBumpOneShort_parameterized_prismIntegrand
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-30T00:08:48.040666+00:00
-- url     : https://prove2.me/theorems/272c28b9-cf20-50ec-9dc0-44ce80f2a520
-- title:
--   Auto: aux left Bump One Short parameterized prism Integrand
-- statement:
--   The parameterized version of the absolute-integrability core for a first prism.
--   The scale parameter is carried inertly through the standard prism coordinates.
--
--   Source: https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L5070-L5246
-- source:
--   https://github.com/roos-j/lean-nct/blob/3e09aa52c478ec69abb02eb250c5e5ed06653c3a/LeanNct/Auto/Reduction/FinalReduction.lean#L5070-L5246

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

theorem Auto.aux_leftBumpOneShort_parameterized_prismIntegrand
    (d : ℕ) (μ : Measure ℝ) [SFinite μ]
    (K : ℝ → KKernel 1)
    (hKmeas : Measurable (Function.uncurry K))
    (F : Fin (d + 1) → SchwartzMap (RealVector (d + 1)) ℝ)
    (hcore : Integrable (fun q : ℝ ×
      ((RealVector 1 × ℝ) × RealVector (d + 1)) =>
      K q.1 q.2.1 *
        F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega)
          (0 : Fin (d + 1))) q.2.2)
      (μ.prod volume)) :
    Integrable (fun q : ℝ ×
      ((RealVector 1 × RealVector 1) × RealVector (d + 1)) =>
      K q.1 (q.2.1.2 - q.2.1.1,
        coordinateSum q.2.1.1 + coordinateSum q.2.2) *
        ∏ h : Fin 1 → Fin 2, ∏ i : Fin (d + 1),
          F (prismIndex (n := d + 1) (k := 1) (by omega) (by omega) i)
            (prismPoint (n := d + 1) (k := 1) (by omega) (by omega)
              q.2.1 q.2.2 h i))
      (μ.prod volume) := by sorry
