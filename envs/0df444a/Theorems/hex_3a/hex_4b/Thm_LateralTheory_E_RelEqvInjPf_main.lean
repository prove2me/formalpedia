-- Prove2me | Theorems.hex_3a.hex_4b.Thm_LateralTheory_E_RelEqvInjPf_main
-- name    : LateralTheory.E.RelEqvInjPf.main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T16:36:02.461706+00:00
-- url     : https://prove2.me/theorems/3a4b2973-e035-5609-83bc-d67bb94b5591
-- title:
--   Rel Eqv Inj Pf: main
-- statement:
--   The Rel Eqv Inj Pf construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelEqvInjPf.lean#L55-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RelEqvInjPf.lean#L55-L139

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

theorem LateralTheory.E.RelEqvInjPf.main {A B A' B' I : CochainComplex C ℤ} (φ : A ⟶ B) (φ' : A' ⟶ B') (α : A' ⟶ A) (β : B' ⟶ B)
    (comm : φ' ≫ β = α ≫ φ) (l m n : ℤ) (hl : l + 1 = m) (hm : m + 1 = n)
    (hαi : Function.Injective (pl α I m)) (hβi : Function.Injective (pl β I n))
    (hβs : Function.Surjective (pl β I m)) :
    Function.Injective (pl (mappingCone.map φ' φ α β comm) I n) := by sorry
