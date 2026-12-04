-- Prove2me | Theorems.hex_2b.hex_a6.Thm_Formalism_FourierDecayAlt_P_CutSH_SFG_RP_radial_entry_lower_zero
-- name    : Formalism.FourierDecayAlt.P.CutSH.SFG.RP.radial_entry_lower_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T17:52:28.050567+00:00
-- url     : https://prove2.me/theorems/2ba6a7ab-fcd6-50c5-ae93-82b78e091edb
-- title:
--   RP: radial entry lower zero
-- statement:
--   The RP construction uses the radial entry lower zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHSFGRadProper.lean#L72-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSHSFGRadProper.lean#L72-L74

import Definitions.hex_34.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFG
import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_1b.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OpApplyZeroNear
import Definitions.hex_33.hex_84.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CoordinateSizesOfHypotheses
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_ae.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSHSFGRadProper
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory
open scoped ComplexConjugate
set_option linter.unusedVariables false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSH Formalism.FourierDecayAlt.P.CutSH.SFG Formalism.FourierDecayAlt.P.CutSH.SFG.RP
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P.PBH
variable {k ρ : ℕ}

theorem Formalism.FourierDecayAlt.P.CutSH.SFG.RP.radial_entry_lower_zero (y : U.RC k 1 ρ) :
    U.Rn k 1 ρ y (U.eB k 1 ρ (Sum.inr 0)) (U.eB k 1 ρ (Sum.inl (Sum.inl 0))) = 0 := by sorry
