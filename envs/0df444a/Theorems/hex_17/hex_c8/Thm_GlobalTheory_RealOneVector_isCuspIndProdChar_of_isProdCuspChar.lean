-- Prove2me | Theorems.hex_17.hex_c8.Thm_GlobalTheory_RealOneVector_isCuspIndProdChar_of_isProdCuspChar
-- name    : GlobalTheory.RealOneVector.isCuspIndProdChar_of_isProdCuspChar
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T22:39:52.57164+00:00
-- url     : https://prove2.me/theorems/17c8f113-917e-5c8f-aaa1-398880c8b1de
-- title:
--   Real One Vector: is Cusp Ind Prod Char of is Prod Cusp Char
-- statement:
--   The Real One Vector construction uses the is Cusp Ind Prod Char of is Prod Cusp Char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspIndProdCharOfIsProdCuspChar.lean#L15-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCuspIndProdCharOfIsProdCuspChar.lean#L15-L21

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
import Definitions.hex_b8.hex_49.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_CuspidalProductMultiplicity
import Definitions.hex_0a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneWhittakerVectorDimHolds
import Definitions.hex_20.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneVectorOfMultiplicityOne
import Definitions.hex_31.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspIndProdCharOfIsProdCuspChar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV Formalism.IndefR.Links NumberField
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RealOneVector

theorem GlobalTheory.RealOneVector.isCuspIndProdChar_of_isProdCuspChar {E : Type} [Field E] [NumberField E] {K : Type} [Field K] (s : K →+* ℂ)
    (Pg : Finset (Pl E)) (r : ℕ) (χ : G0 Pg r → K) (h : GlobalTheory.IndefiniteRowSideFullHecke.CuspidalProductMultiplicity.IsProdCuspChar s Pg r χ) :
    GlobalTheory.IndefiniteRowSideFullHecke.CuspidalInducedCharacter.IsCuspIndProdChar Pg r s χ := by sorry
