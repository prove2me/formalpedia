-- Prove2me | Theorems.hex_46.hex_6a.Thm_GroundTheory_Global_IdeleClassLimit_isMulCommutative_of_le_sup_zhatField
-- name    : GroundTheory.Global.IdeleClassLimit.isMulCommutative_of_le_sup_zhatField
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:06:10.960639+00:00
-- url     : https://prove2.me/theorems/466a7f8b-42b7-5472-b855-b3ff034b3e50
-- title:
--   Idele Class Limit: is Mul Commutative of le sup zhat Field
-- statement:
--   The Idele Class Limit construction uses the is Mul Commutative of le sup zhat Field property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/InfKerDegreeLeOfLeSupZhatField.lean#L114-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/GlobalReciprocity/InfKerDegreeLeOfLeSupZhatField.lean#L114-L127

import Mathlib
import Definitions.hex_72.hex_6b.Def_GroundTheory_GlobalFields_IdeleClassGroup_Theory
import Definitions.hex_08.hex_97.Def_GroundTheory_GlobalFields_NormResidueSymbol_Cyclotomic
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
import Definitions.hex_b8.hex_f1.Def_GroundTheory_GlobalFields_GlobalReciprocity_InfKerDegreeLeOfLeSupZhatField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open NumberField IntermediateField GroundTheory.LocalField.Abstract
open scoped GroundTheory.LocalField.Abstract
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
open GroundTheory.Global.IdeleClassLimit
open FiniteSubfield RationalSymbol CyclotomicSymbol _root_.GroundTheory.Global.Cyclotomic
variable (K L : FiniteSubfield)
variable [Fact (K ≤ L)] [(L.1.fixingSubgroup.subgroupOf K.1.fixingSubgroup).Normal]

theorem GroundTheory.Global.IdeleClassLimit.isMulCommutative_of_le_sup_zhatField (hL : L.1 ≤ K.1 ⊔ zhatField) :
    IsMulCommutative (L.1 ≃ₐ[K.1] L.1) := by sorry
