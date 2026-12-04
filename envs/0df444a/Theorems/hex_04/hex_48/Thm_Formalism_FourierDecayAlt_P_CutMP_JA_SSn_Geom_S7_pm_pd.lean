-- Prove2me | Theorems.hex_04.hex_48.Thm_Formalism_FourierDecayAlt_P_CutMP_JA_SSn_Geom_S7_pm_pd
-- name    : Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7.pm_pd
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T19:10:19.450386+00:00
-- url     : https://prove2.me/theorems/044841fe-e122-5c43-a00b-bdd99e552070
-- title:
--   S7: pm pd
-- statement:
--   The S7 construction uses the pm pd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomUBL.lean#L98-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutJASSnGeomUBL.lean#L98-L117

import Definitions.hex_5c.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBLTools
import Definitions.hex_82.hex_a7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutJASSnGeomUBL
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.JA Formalism.FourierDecayAlt.P.CutMP.JA.SSn Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.BetaSesquilinearity PI.UnitaryCorollaryDerivatives.CRH Formalism.FourierDecayAlt.P.AdmissibleLieWords Formalism.FourierDecayAlt.P.PartialDerivativeAlgebra
open scoped ContDiff Matrix ComplexConjugate
noncomputable section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7
variable {k r : ℕ}

theorem Formalism.FourierDecayAlt.P.CutMP.JA.SSn.Geom.S7.pm_pd (z : Fin (2 * r + k + 1) → ℂ) (v : Mat k r → Fin (2 * r + k + 1) → ℂ) {a : ℕ}
    (hv : ∀ j, U.IsPolyDeg a (fun g => v g j)) (i : Fin (2 * r + k + 1)) :
    U.IsPolyDeg a (fun g : Mat k r => PI.UnitaryGroupMassFormula.GsFr.prW k r z (v g) i) := by sorry
