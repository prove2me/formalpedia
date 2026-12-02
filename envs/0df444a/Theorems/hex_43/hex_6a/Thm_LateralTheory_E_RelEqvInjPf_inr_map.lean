-- Prove2me | Theorems.hex_43.hex_6a.Thm_LateralTheory_E_RelEqvInjPf_inr_map
-- name    : LateralTheory.E.RelEqvInjPf.inr_map
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T16:36:01.016893+00:00
-- url     : https://prove2.me/theorems/436a07a9-534e-5aa8-bb36-9f2915019aff
-- title:
--   Rel Eqv Inj Pf: inr map
-- statement:
--   The Rel Eqv Inj Pf construction uses the inr map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelEqvInjPf.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelEqvInjPf.lean#L14-L16

import Definitions.hex_68.hex_75.Def_Development_EtaleCohomology_EtaleSheaves_RelDescPf
import Definitions.hex_bf.hex_5f.Def_Development_EtaleCohomology_EtaleSheaves_RelEqvInjPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.RelEqvInjPf
set_option linter.unusedSectionVars false
variable {C : Type*} [Category C] [Preadditive C] [HasBinaryBiproducts C]

theorem LateralTheory.E.RelEqvInjPf.inr_map {A B A' B' : CochainComplex C ℤ} (φ : A ⟶ B) (φ' : A' ⟶ B') (α : A' ⟶ A) (β : B' ⟶ B)
    (comm : φ' ≫ β = α ≫ φ) : mappingCone.inr φ' ≫ mappingCone.map φ' φ α β comm = β ≫ mappingCone.inr φ := by sorry
