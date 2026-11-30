-- Prove2me | Theorems.hex_21.hex_38.Thm_UpperTheory_V_B5_algebraMap_signedInvolutionQuotientDet_mem_span
-- name    : UpperTheory.V.B5.algebraMap_signedInvolutionQuotientDet_mem_span
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T00:16:40.67455+00:00
-- url     : https://prove2.me/theorems/21380fa2-0237-40d3-b40a-45ac127f0ea7
-- title:
--   B5: algebra Map signed Involution Quotient Det mem span
-- statement:
--   The B5 construction uses the algebra Map signed Involution Quotient Det mem span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/AlgebraMapSignedInvolutionQuotientDetMemSpan.lean#L8-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/StickelbergerCharacterEval/AlgebraMapSignedInvolutionQuotientDetMemSpan.lean#L8-L38

import Definitions.hex_7b.hex_89.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemZpowersIff
import Definitions.hex_08.hex_41.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_MemSpanOrderTwoRelationIffCoordsEqZero
import Definitions.hex_e3.hex_35.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_Mulvec
import Definitions.hex_c6.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_ExistsLinearEquivQuotientByOrderTwoCoords
import Definitions.hex_e5.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_StickelbergerCharacterEval_AlgebraMapSignedInvolutionQuotientDetMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset UpperTheory.V.Bern UpperTheory.V.B4 UpperTheory.V.B5

theorem UpperTheory.V.B5.algebraMap_signedInvolutionQuotientDet_mem_span :
    ∀ {A : Type} [CommRing A] {Γ : Type} [CommGroup Γ] [Finite Γ] (c : Γ) (ε : ℤ), c * c = 1 → c ≠ 1 → ε * ε = 1 → ∀ z : MonoidAlgebra A Γ, algebraMap A (MonoidAlgebra A Γ) (detR c ε z) ∈ Ideal.span {rel A c ε, z} := by sorry
