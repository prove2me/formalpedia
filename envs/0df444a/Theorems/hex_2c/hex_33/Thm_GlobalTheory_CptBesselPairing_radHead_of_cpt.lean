-- Prove2me | Theorems.hex_2c.hex_33.Thm_GlobalTheory_CptBesselPairing_radHead_of_cpt
-- name    : GlobalTheory.CptBesselPairing.radHead_of_cpt
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:11:21.987336+00:00
-- url     : https://prove2.me/theorems/2c3386dc-0e86-5b51-9fc1-8e14aa9907b9
-- title:
--   Cpt Bessel Pairing: rad Head of cpt
-- statement:
--   The Cpt Bessel Pairing construction uses the rad Head of cpt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LevelModuleFormEqIntegralOfCompactCoeff.lean#L348-L411
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LevelModuleFormEqIntegralOfCompactCoeff.lean#L348-L411

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_20.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardPairingOfHeads
import Definitions.hex_c8.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeadGermSmoothExtension
import Definitions.hex_25.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadialExhaustion
import Definitions.hex_d9.hex_91.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AeNeZeroComplex
import Definitions.hex_1d.hex_1e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemLevelZeroOfMemGroup
import Definitions.hex_17.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelModuleFormEqIntegralOfCompactCoeff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CptBesselPairing
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBP
open scoped ComplexConjugate

theorem GlobalTheory.CptBesselPairing.radHead_of_cpt (hOne : FormConstOneCpt) (hZN : PBO.ZetaNormExists) (hHP : HeadPic) : KB.RadHead := by sorry
