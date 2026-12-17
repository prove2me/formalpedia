-- Prove2me | Theorems.hex_32.hex_9e.Thm_GlobalTheory_ShFam_Pad_AdmTest_finiteTwisting_not_isGenerator
-- name    : GlobalTheory.ShFam.Pad.AdmTest.finiteTwisting_not_isGenerator
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:42:17.525332+00:00
-- url     : https://prove2.me/theorems/329e5141-0b68-5282-bfb0-4d5d96c3295c
-- title:
--   Adm Test: finite Twisting not is Generator
-- statement:
--   The Adm Test construction uses the finite Twisting not is Generator property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FiniteTwistingNotIsGenerator.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FiniteTwistingNotIsGenerator.lean#L18-L19

import Mathlib
import Definitions.hex_77.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LineModel
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_cb.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuationLtOneOfInvNotMem
import Definitions.hex_e3.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FiniteTwistingNotIsGenerator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo GlobalTheory.LocM
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Pad.AdmTest

theorem GlobalTheory.ShFam.Pad.AdmTest.finiteTwisting_not_isGenerator (R : Type) [CommRing R] [Nontrivial R] (N : ℕ) (t : (finiteCoverTwistingSheaf R (N + 1)).lb.Gen) : ¬ t.IsGen := by sorry
