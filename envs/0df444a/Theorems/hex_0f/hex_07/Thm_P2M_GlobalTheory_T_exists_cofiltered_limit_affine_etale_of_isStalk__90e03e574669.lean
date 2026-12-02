-- Prove2me | Theorems.hex_0f.hex_07.Thm_P2M_GlobalTheory_T_exists_cofiltered_limit_affine_etale_of_isStalk__90e03e574669
-- name    : P2M_GlobalTheory_T_exists_cofiltered_limit_affine_etale_of_isStalk__90e03e574669
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:39:56.784967+00:00
-- url     : https://prove2.me/theorems/0f073484-1c27-5a6e-95fb-4ab95f630274
-- title:
--   P2 M Global Theory T exists cofiltered limit affine etale of is Stalk  90e03e574669: P2 M Global Theory T exists cofiltered limit affine etale of is Stalk  90e03e574669
-- statement:
--   The P2 M Global Theory T exists cofiltered limit affine etale of is Stalk  90e03e574669 construction uses the P2 M Global Theory T exists cofiltered limit affine etale of is Stalk  90e03e574669 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCofilteredLimitAffineEtaleOfIsStalkStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCofilteredLimitAffineEtaleOfIsStalkStatement.lean#L7-L8

import Mathlib
import Definitions.hex_73.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCofilteredLimitAffineEtaleOfIsStalk
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_ac.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCofilteredLimitAffineEtaleOfIsStalkStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_cofiltered_limit_affine_etale_of_isStalk__90e03e574669 : ∀ (S : Scheme.{0}) (O : Type) [CommRing O] (s : Spec (CommRingCat.of O) ⟶ S), IsStalk O s → ∃ (I : Type) (_ : SmallCategory I) (_ : IsCofiltered I) (G : I ⥤ Over S) (π : (Functor.const I).obj (Over.mk s) ⟶ G), Nonempty (IsLimit (Cone.mk _ π)) ∧ ∀ i, IsAffine (G.obj i).left ∧ Etale (G.obj i).hom := by sorry

alias «GlobalTheory».«T».«exists_cofiltered_limit_affine_etale_of_isStalk'» := P2M_GlobalTheory_T_exists_cofiltered_limit_affine_etale_of_isStalk__90e03e574669
