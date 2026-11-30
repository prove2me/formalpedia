-- Prove2me | Theorems.hex_2d.hex_74.Thm_P2M_GlobalTheory_SmGL_Exponents_prod__equiv_multiProd_f4bc7e4f4278
-- name    : P2M_GlobalTheory_SmGL_Exponents_prod__equiv_multiProd_f4bc7e4f4278
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:27:26.548855+00:00
-- url     : https://prove2.me/theorems/2d744bc5-47e3-5b99-a955-f3e4827ff239
-- title:
--   P2 M Global Theory Sm GL Exponents prod  equiv multi Prod f4bc7e4f4278: P2 M Global Theory Sm GL Exponents prod  equiv multi Prod f4bc7e4f4278
-- statement:
--   The P2 M Global Theory Sm GL Exponents prod  equiv multi Prod f4bc7e4f4278 construction uses the P2 M Global Theory Sm GL Exponents prod  equiv multi Prod f4bc7e4f4278 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicProductTwoRepsEquivTwoBlockInduction.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ParabolicProductTwoRepsEquivTwoBlockInduction.lean#L76-L81

import Mathlib
import Definitions.hex_e8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InstAddCommGroupTwo
import Definitions.hex_fc.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParabolicProductTwoRepsEquivTwoBlockInduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SmGL.Exponents ValuativeRel
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SmGL GlobalTheory.SmGL.Exponents

theorem P2M_GlobalTheory_SmGL_Exponents_prod__equiv_multiProd_f4bc7e4f4278 (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] (r t : ℕ) (V : Type) [AddCommGroup V] [Module ℂ V] (W : Type)
    [AddCommGroup W] [Module ℂ W] (π₁ : Representation ℂ (GL (Fin r) k) V)
    (π₂ : Representation ℂ (GL (Fin t) k) W) :
    Nonempty ((prod₂ π₁ π₂).Equiv (multiProd (two (stdSum (rfl : r + t = r + t))) (twoRep π₁ π₂))) := by sorry

alias «GlobalTheory».«SmGL».«Exponents».«prod₂_equiv_multiProd» := P2M_GlobalTheory_SmGL_Exponents_prod__equiv_multiProd_f4bc7e4f4278
