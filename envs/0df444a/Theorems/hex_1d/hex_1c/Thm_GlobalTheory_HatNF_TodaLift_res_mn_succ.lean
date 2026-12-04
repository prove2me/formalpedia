-- Prove2me | Theorems.hex_1d.hex_1c.Thm_GlobalTheory_HatNF_TodaLift_res_mn_succ
-- name    : GlobalTheory.HatNF.TodaLift.res_mn_succ
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:11:59.205099+00:00
-- url     : https://prove2.me/theorems/1d1cc3e2-19b6-59ce-92c9-087d48210f9b
-- title:
--   Toda Lift: res mn succ
-- statement:
--   The Toda Lift construction uses the res mn succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPolyDiffOpRadialPartEqShiftedOperator.lean#L109-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ExistsPolyDiffOpRadialPartEqShiftedOperator.lean#L109-L157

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

theorem GlobalTheory.HatNF.TodaLift.res_mn_succ {z z' : Fin (2 * r + k + 1) → ℂ} (hz : inWb k r z) (hz' : inWb k r z') (hD : IsOpen D)
    (hDN : ∀ g ∈ Glev k r 0 ∩ D, ∀ n ∈ Nlev k r 0, n * g ∈ D) {J : Mx k r → E} (hS : SmoothLev k r 0 D J)
    (hL : LeftEq k r z 0 D J) (hR : RightEq k r z' 0 D J) (hg : g ∈ Glev k r (Fin.last r))
    (hc : c ∈ OmX r) (hx : wCell k r (Fin.last r) c * g ∈ D) (Y : ℂ) (m : ℕ) (hm : m + 2 ≤ r) :
    resG k r (Fin.last r) (ap hD J hS (mn hD Y (m + 2) hm)) c g =
      Y • resG k r (Fin.last r) (ap hD J hS (mn hD Y (m + 1) (by omega))) c g +
        pOp ⟨m + 1, by omega⟩ (fun c' => resG k r (Fin.last r) (ap hD J hS (mn hD Y (m + 1) (by omega))) c' g) c -
        (c ⟨m + 1, by omega⟩ / c ⟨m, by omega⟩) • resG k r (Fin.last r) (ap hD J hS (mn hD Y m (by omega))) c g := by sorry
