-- Prove2me | Theorems.hex_09.hex_ae.Thm_GlobalTheory_HatNF_TodaLift_res_ap_torus
-- name    : GlobalTheory.HatNF.TodaLift.res_ap_torus
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:47:12.152089+00:00
-- url     : https://prove2.me/theorems/09ae482b-7df7-5f60-a380-fd12b0f89657
-- title:
--   Toda Lift: res ap torus
-- statement:
--   The Toda Lift construction uses the res ap torus property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPolyDiffOpRadialPartEqShiftedOperator.lean#L78-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPolyDiffOpRadialPartEqShiftedOperator.lean#L78-L97

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_4d.hex_c7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EventuallyLevelPointMemOpen
import Definitions.hex_10.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLTorus
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_de.hex_c5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChainFirstIdentity
import Definitions.hex_da.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeylCellRange_ReflectionMultiplicationOnBigCell
import Definitions.hex_13.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PolyLiftOfSmoothComm
import Definitions.hex_03.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorSumPolynomialOperator
import Definitions.hex_e5.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CellMulExp
import Definitions.hex_8f.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ActualAlgebraFacts
import Definitions.hex_e3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsPolyDiffOpRadialPartEqShiftedOperator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.HatNF GlobalTheory.HatNF.TodaLift
open Matrix Filter Topology Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.Q Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.Qx5 GlobalTheory.HatNF.CellRules
noncomputable section
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {D : Set (Mx k r)}
variable {g : Mx k r} {c : Fin r → ℂ}

theorem GlobalTheory.HatNF.TodaLift.res_ap_torus (hD : IsOpen D) {J : Mx k r → E} (hS : SmoothLev k r 0 D J) (hg : g ∈ Glev k r (Fin.last r))
    (hc : c ∈ OmX r) (hx : wCell k r (Fin.last r) c * g ∈ D) (Y : ℂ) (a : Fin r) (x : LevelPointCoordinates.SB E hD) :
    resG k r (Fin.last r)
        (ap hD J hS (Tm (LevelPointCoordinates.EB hD) (Y + ((2 * r + k : ℕ) : ℂ) / 2 - (a.val : ℂ)) (eI k r a) (eI k r a) * x)) c g =
      Y • resG k r (Fin.last r) (ap hD J hS x) c g + pOp a (fun c' => resG k r (Fin.last r) (ap hD J hS x) c' g) c := by sorry
