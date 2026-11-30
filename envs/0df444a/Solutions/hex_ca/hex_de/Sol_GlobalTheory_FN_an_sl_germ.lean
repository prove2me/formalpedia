-- Prove2me | solution 1 for GlobalTheory.FN.an_sl_germ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T16:41:56.45464+00:00
-- url     : https://prove2.me/submissions/4a9fa002-83d5-43be-99a6-d0a32c841726

import Mathlib
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ZetaActRefl
import Definitions.hex_72.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemRingOfInR
import Definitions.hex_7b.hex_33.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModQPrin
import Definitions.hex_ee.hex_96.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModJTau
import Definitions.hex_77.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmpPropsStatement
import Definitions.hex_00.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UpperHalfPlaneGermRingHomAndRestrictStatement
import Definitions.hex_24.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TendstoMobCodiscreteWithinStatement
import Definitions.hex_fb.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FractionFieldExtClosureInjectiveStatement
import Definitions.hex_7a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ModularFunctionFractionFieldAnSlGerm
import Theorems.hex_9d.hex_77.Thm_GlobalTheory_FN_germCompMob_coe
import Theorems.hex_17.hex_fa.Thm_GlobalTheory_T_cmp_mul_ofSL_and_up_cmp_eq_up_mob
import Theorems.hex_4f.hex_fd.Thm_GlobalTheory_T_fractionField_ext_closure_injective
import Theorems.hex_64.hex_7f.Thm_GlobalTheory_T_upperHalfPlane_germ_ringHom_and_restrict


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups ModularForm Manifold BigOperators
open GlobalTheory.QFam GlobalTheory.WpFam GlobalTheory.KZ GlobalTheory.FN
open ReciprocityTheory.ChartRestriction.L1 (DD jT IsMF)
open ModularForm (E₄ E₆)
noncomputable section
open GlobalTheory GlobalTheory.FN
namespace GlobalTheory.FN
theorem _root_.solution : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] (ε : Ω →+* ℂ) (T : Frac Ω ε) (g : GQ) (f : T.K) (φ : ℂ → ℂ), T.an f = (φ : Mero) → T.an (T.sl g f) = ((fun z => φ (mob g z)) : Mero) := by
  intro Ω _ _ _ ε T g f φ hf
  have key : T.an.comp ((T.sl g : T.K ≃ₐ[Ω] T.K) : T.K →+* T.K) = (germCompMob g).comp T.an := by
    apply (GlobalTheory.T.fractionField_ext_closure_injective Ω ε T).1 Mero
    intro a
    obtain ⟨a', ha', hs⟩ := (GlobalTheory.T.fractionField_ext_closure_injective Ω ε T).2.1 g a
    simp only [RingHom.comp_apply]
    rw [show ((T.sl g : T.K ≃ₐ[Ω] T.K) : T.K →+* T.K) (T.io a) = T.sl g (T.io a) from rfl, hs, T.an_io, T.an_io]
    unfold germ
    rw [germCompMob_coe]
    apply (GlobalTheory.T.upperHalfPlane_germ_ringHom_and_restrict).2.2.1
    intro z hz
    rw [ha']
    exact (GlobalTheory.T.cmp_mul_ofSL_and_up_cmp_eq_up_mob).2.2.2 g a z hz
  have h2 := RingHom.congr_fun key f
  simp only [RingHom.comp_apply] at h2
  rw [show ((T.sl g : T.K ≃ₐ[Ω] T.K) : T.K →+* T.K) f = T.sl g f from rfl] at h2
  rw [h2, hf, germCompMob_coe]
end GlobalTheory.FN
