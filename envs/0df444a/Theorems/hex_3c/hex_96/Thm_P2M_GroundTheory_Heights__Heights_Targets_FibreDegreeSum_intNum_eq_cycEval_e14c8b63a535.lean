-- Prove2me | Theorems.hex_3c.hex_96.Thm_P2M_GroundTheory_Heights__Heights_Targets_FibreDegreeSum_intNum_eq_cycEval_e14c8b63a535
-- name    : P2M_GroundTheory_Heights__Heights_Targets_FibreDegreeSum_intNum_eq_cycEval_e14c8b63a535
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T22:59:18.462163+00:00
-- url     : https://prove2.me/theorems/3c96d921-b2cb-5bd7-a92e-7590e1af9f8b
-- title:
--   P2 M Ground Theory Heights  Heights Targets Fibre Degree Sum int Num eq cyc Eval e14c8b63a535: P2 M Ground Theory Heights  Heights Targets Fibre Degree Sum int Num eq cyc Eval e14c8b63a535
-- statement:
--   The P2 M Ground Theory Heights  Heights Targets Fibre Degree Sum int Num eq cyc Eval e14c8b63a535 construction uses the P2 M Ground Theory Heights  Heights Targets Fibre Degree Sum int Num eq cyc Eval e14c8b63a535 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PFibreDegreeSum.lean#L22-L167
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/OrbitLimits/PFibreDegreeSum.lean#L22-L167

import Mathlib
import Definitions.hex_6c.hex_bb.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_StatementsDegreeFibre
import Definitions.hex_06.hex_5e.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Assembly
import Definitions.hex_7e.hex_77.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_WeightedHomogeneousComponentMap
import Definitions.hex_ec.hex_8a.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_GeoNum
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_f6.hex_22.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CycDim
import Definitions.hex_fb.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PFibreDegreeSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Targets
open MvPolynomial
noncomputable section
attribute [local instance] MvPolynomial.algebraMvPolynomial
open NumbersDVR

theorem P2M_GroundTheory_Heights__Heights_Targets_FibreDegreeSum_intNum_eq_cycEval_e14c8b63a535 (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type)
    [∀ k, Fintype (ι k)] (P : Ideal (MRing ι ℤ)) (e : ℕ) (a : Fin e → K → ℤ) (p : ℕ)
    [Fact p.Prime] (hP : ReciprocityTheory.ChartRestriction.G.Geo.IsArithVar P (e + 1)) :
    intNum ℚ (P.map (MvPolynomial.map (Int.castRingHom ℚ))) a =
      NumbersDVR.cycEval (fun W ↦ intNum (ZMod p) (W.map (MvPolynomial.map (Int.castRingHom (ZMod p)))) a)
        (NumbersDVR.divCycle P (C (p : ℤ))) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Targets».«FibreDegreeSum».«intNum_eq_cycEval» := P2M_GroundTheory_Heights__Heights_Targets_FibreDegreeSum_intNum_eq_cycEval_e14c8b63a535
