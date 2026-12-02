-- Prove2me | solution 1 for LateralTheory.E.PushGluePf.PushGlue_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T16:36:23.422156+00:00
-- url     : https://prove2.me/submissions/37cbe83b-5535-4836-8be3-a132402cce14

import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
import Definitions.hex_c5.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_PushGluePf
import Theorems.hex_00.hex_4c.Thm_LateralTheory_E_PushGluePf_pS_comp
import Theorems.hex_0c.hex_f4.Thm_LateralTheory_E_PushGluePf_pi_bij
import Theorems.hex_aa.hex_7c.Thm_LateralTheory_E_PushGluePf_pushout_pi
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.KillCokPf.Asm
open scoped TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.PushGluePf
namespace LateralTheory.E.PushGluePf
theorem _root_.solution (hC : Coprod) : LateralTheory.E.KillCokPf.Glue.PushGlue := by
  intro _ q _ i D Y' φ' m y ι _ D₁ e _ hk
  classical
  choose Y₁ u φ₁ hpo hz using hk
  choose z hz using hz
  obtain ⟨z₀, hz₀⟩ := (pi_bij hC (ZMod q) (tw q i) m D₁).2 z
  have hz₀' : ∀ j, pS _ (tw q i) m (ev D₁ j) z₀ = z j := fun j => congrFun hz₀ j
  let u'' : Y' ⟶ CommRingCat.of (∀ k, Y₁ k) := CommRingCat.ofHom (Pi.ringHom fun k => (u k).hom)
  let φ'' : CommRingCat.of (∀ k, D₁ k) ⟶ CommRingCat.of (∀ k, Y₁ k) :=
    CommRingCat.ofHom (Pi.ringHom fun k => (φ₁ k).hom.comp (Pi.evalRingHom (fun k => D₁ k) k))
  refine ⟨CommRingCat.of (∀ k, Y₁ k), u'', φ'', ?_, z₀, ?_⟩
  · exact pushout_pi φ' D₁ e Y₁ u φ₁ hpo
  · apply (pi_bij hC (ZMod q) (tw q i) m Y₁).1
    funext j
    have e1 : φ'' ≫ ev Y₁ j = ev D₁ j ≫ φ₁ j := rfl
    have e2 : u'' ≫ ev Y₁ j = u j := rfl
    show pS _ (tw q i) m (ev Y₁ j) (pS _ (tw q i) m φ'' z₀) = pS _ (tw q i) m (ev Y₁ j) (pS _ (tw q i) m u'' y)
    rw [← pS_comp, ← pS_comp, e1, e2, pS_comp, hz₀']
    exact hz j
end LateralTheory.E.PushGluePf
