-- Prove2me | Theorems.hex_06.hex_94.Thm_P2M_GlobalTheory_LawOfSquares_idlE_mul__520a86f80b3b
-- name    : P2M_GlobalTheory_LawOfSquares_idlE_mul__520a86f80b3b
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T04:11:26.962401+00:00
-- url     : https://prove2.me/theorems/0694179f-1a94-5a4c-808f-a7d1c3006c21
-- title:
--   P2 M Global Theory Law Of Squares idl E mul  520a86f80b3b: P2 M Global Theory Law Of Squares idl E mul  520a86f80b3b
-- statement:
--   The P2 M Global Theory Law Of Squares idl E mul  520a86f80b3b construction uses the P2 M Global Theory Law Of Squares idl E mul  520a86f80b3b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LawOfSquaresSelfDualSplitLattice.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LawOfSquaresSelfDualSplitLattice.lean#L18-L19

import Mathlib
import Definitions.hex_3e.hex_34.Def_Formalism_LocalToGlobal_ProjectiveLattices_ThClass
import Definitions.hex_92.hex_21.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIndexIdeal
import Definitions.hex_a1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_NotIsOfFinOrderUnitQuot
import Definitions.hex_ce.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonIndexIdealInfSupLatticesStatement
import Definitions.hex_7e.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetSpanConjMulIntegralOfIntegralPairingStatement
import Definitions.hex_d6.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSquareAbsNormConjInvariantMovedPrimesIdealStatement
import Definitions.hex_2e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LawOfSquaresSelfDualSplitLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open GlobalTheory GlobalTheory.LawOfSquares
open NumberField IsDedekindDomain Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.IndefiniteRowSideFullHecke.DeterminantCharacterIdentity GlobalTheory.BetaEx GlobalTheory.ClassScalarCompare
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
omit [NumberField E]

theorem P2M_GlobalTheory_LawOfSquares_idlE_mul__520a86f80b3b (I J : Ideal (𝓞 E)) : idlE (I * J) = idlE I * idlE J := by sorry

alias «GlobalTheory».«LawOfSquares».«idlE_mul'» := P2M_GlobalTheory_LawOfSquares_idlE_mul__520a86f80b3b
