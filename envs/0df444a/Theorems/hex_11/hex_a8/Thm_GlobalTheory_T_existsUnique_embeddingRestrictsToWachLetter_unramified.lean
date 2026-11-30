-- Prove2me | Theorems.hex_11.hex_a8.Thm_GlobalTheory_T_existsUnique_embeddingRestrictsToWachLetter_unramified
-- name    : GlobalTheory.T.existsUnique_embeddingRestrictsToWachLetter_unramified
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:23:49.694269+00:00
-- url     : https://prove2.me/theorems/11a8d4df-8690-55be-9d0a-38e68cac2ae6
-- title:
--   T: exists Unique embedding Restricts To Wach Letter unramified
-- statement:
--   The T construction uses the exists Unique embedding Restricts To Wach Letter unramified property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsUniqueEmbeddingRestrictsToWachLetterUnramiStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsUniqueEmbeddingRestrictsToWachLetterUnramiStatement.lean#L9-L10

import Mathlib
import Definitions.hex_84.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueEmbeddingRestrictsToWachLetterUnrami
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_f8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsUniqueEmbeddingRestrictsToWachLetterUnramiStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.existsUnique_embeddingRestrictsToWachLetter_unramified : ∀ {l : ℕ} [Fact l.Prime] (P : LocPrime l) (K LL : FinExt l) (W : Wach P K LL), K.1 ≤ MaximalUnramifiedExtension l → ∀ a, ∃! τ : ↥K.1 →ₐ[ℚ_[l]] ↥LL.1, Over W τ a := by sorry
