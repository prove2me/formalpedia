-- Prove2me | Theorems.hex_19.hex_f8.Thm_GlobalTheory_T_residue_field_card_eq_norm
-- name    : GlobalTheory.T.residue_field_card_eq_norm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:51:57.808097+00:00
-- url     : https://prove2.me/theorems/19f89e0d-4027-5b03-8191-42fd18cc1a74
-- title:
--   T: residue field card eq norm
-- statement:
--   The T construction uses the residue field card eq norm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResidueFieldCardEqNormStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResidueFieldCardEqNormStatement.lean#L8-L9

import Mathlib
import Definitions.hex_6f.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueFieldCardEqNorm
import Definitions.hex_c6.hex_58.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__PoitouTateNormalised_a407f4592f87c8cd
import Definitions.hex_68.hex_91.Def_GroundTheory_LocalFields_MainTheorem
import Definitions.hex_3f.hex_95.Def_GroundTheory_GlobalFields_LocalFieldAtPlace
import Definitions.hex_2c.hex_de.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueFieldCardEqNormStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ValuativeRel
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.residue_field_card_eq_norm : ∀ (F : Type) [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F)), Nat.card 𝓀[v.adicCompletion F] = normV v := by sorry
