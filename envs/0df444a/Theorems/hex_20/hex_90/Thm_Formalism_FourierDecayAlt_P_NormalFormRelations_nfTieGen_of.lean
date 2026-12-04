-- Prove2me | Theorems.hex_20.hex_90.Thm_Formalism_FourierDecayAlt_P_NormalFormRelations_nfTieGen_of
-- name    : Formalism.FourierDecayAlt.P.NormalFormRelations.nfTieGen_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T17:56:53.168678+00:00
-- url     : https://prove2.me/theorems/2090625e-dc18-5239-884f-358f6df28aaa
-- title:
--   Normal Form Relations: nf Tie Gen of
-- statement:
--   The Normal Form Relations construction uses the nf Tie Gen of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NfTieHatSOf.lean#L87-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/AutomorphicTheory/JacobiDiagonalBounds/NfTieHatSOf.lean#L87-L258

import Definitions.hex_69.hex_34.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_EvQTrJBFF
import Definitions.hex_13.hex_37.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NFFinal
import Definitions.hex_ae.hex_36.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_Vander
import Definitions.hex_a5.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutNFCoreNS
import Definitions.hex_a0.hex_45.Def_CompanionTheory_AutomorphicTheory_JacobiDiagonalBounds_NfTieHatSOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutBP Formalism.FourierDecayAlt.P.CutMP Formalism.FourierDecayAlt.P.CutMP.Gauge Formalism.MainStatements.NFTie
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NormalFormRelations
noncomputable section

theorem Formalism.FourierDecayAlt.P.NormalFormRelations.nfTieGen_of (hK : GCore) : NFTieGen := by sorry
