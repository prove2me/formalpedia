-- Prove2me | Theorems.hex_1d.hex_b7.Thm_P2M_GlobalTheory_T_etale_adjoin_baseChange_image__293725356b62
-- name    : P2M_GlobalTheory_T_etale_adjoin_baseChange_image__293725356b62
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T13:32:31.625814+00:00
-- url     : https://prove2.me/theorems/1db7da4b-8205-534b-8fd6-349459232396
-- title:
--   P2 M Global Theory T etale adjoin base Change image  293725356b62: P2 M Global Theory T etale adjoin base Change image  293725356b62
-- statement:
--   The P2 M Global Theory T etale adjoin base Change image  293725356b62 construction uses the P2 M Global Theory T etale adjoin base Change image  293725356b62 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAdjoinBaseChangeImageStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleAdjoinBaseChangeImageStatement.lean#L6-L7

import Mathlib
import Definitions.hex_33.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAdjoinBaseChangeImage
import Mathlib
import Definitions.hex_dd.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleAdjoinBaseChangeImageStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_etale_adjoin_baseChange_image__293725356b62 : ∀ (R S B : Type) [CommRing R] [CommRing S] [CommRing B] [Algebra R S] [Algebra S B] [Algebra R B] [IsScalarTower R S B] (A₀ : Subalgebra R S) (B₀ : Type) [CommRing B₀] [Algebra A₀ B₀] [Algebra.Etale A₀ B₀] (e : B ≃ₐ[S] S ⊗[A₀] B₀) (S' : Subalgebra R S), A₀ ≤ S' → ∃ (_ : Algebra S' ↥(Algebra.adjoin R ((algebraMap S B) '' (S' : Set S) ∪ Set.range (fun b : B₀ => e.symm (1 ⊗ₜ b))))) (_ : IsScalarTower R S' ↥(Algebra.adjoin R ((algebraMap S B) '' (S' : Set S) ∪ Set.range (fun b : B₀ => e.symm (1 ⊗ₜ b))))), Algebra.Etale S' ↥(Algebra.adjoin R ((algebraMap S B) '' (S' : Set S) ∪ Set.range (fun b : B₀ => e.symm (1 ⊗ₜ b)))) := by sorry

alias «GlobalTheory».«T».«etale_adjoin_baseChange_image'» := P2M_GlobalTheory_T_etale_adjoin_baseChange_image__293725356b62
