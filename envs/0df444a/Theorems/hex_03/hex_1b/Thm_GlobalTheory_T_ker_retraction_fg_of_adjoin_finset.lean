-- Prove2me | Theorems.hex_03.hex_1b.Thm_GlobalTheory_T_ker_retraction_fg_of_adjoin_finset
-- name    : GlobalTheory.T.ker_retraction_fg_of_adjoin_finset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:48:37.634292+00:00
-- url     : https://prove2.me/theorems/031bab05-1060-46a8-ab1a-6c693447dc24
-- title:
--   T: ker retraction fg of adjoin finset
-- statement:
--   The T construction uses the ker retraction fg of adjoin finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerRetractionFgStatement.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KerRetractionFgStatement.lean#L9-L10

import Mathlib
import Definitions.hex_64.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerRetractionFg
import Mathlib
import Definitions.hex_30.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HInv
import Definitions.hex_95.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RingKrullDimLtTopOfEssFiniteType
import Definitions.hex_5d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerRetractionFgStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.ker_retraction_fg_of_adjoin_finset : ∀ (D T E : Type) [CommRing D] [CommRing T] [Algebra D T] [CommRing E] [Algebra D E] (ι : T →ₐ[D] E) (F : Finset E), Algebra.adjoin D (Set.range ι ∪ (F : Set E)) = ⊤ → ∀ χ : E →ₐ[D] T, χ.comp ι = AlgHom.id D T → (RingHom.ker χ).FG := by sorry
