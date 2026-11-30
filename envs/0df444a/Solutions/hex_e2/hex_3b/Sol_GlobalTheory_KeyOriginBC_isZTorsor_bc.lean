-- Prove2me | solution 1 for GlobalTheory.KeyOriginBC.isZTorsor_bc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:09:15.047141+00:00
-- url     : https://prove2.me/submissions/92c9d530-55eb-472b-a656-d26c40fa725e

import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_c0.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OriginIdeal
import Definitions.hex_d5.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosureFiniteEtale
import Definitions.hex_56.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PointAtZero
import Definitions.hex_a5.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIffEtaleAt
import Definitions.hex_f3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZModTorsorFiniteProjectiveBaseChange
import Definitions.hex_34.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapMaximalIdealEqOrigin
import Theorems.hex_b6.hex_b3.Thm_GlobalTheory_LocAcyc_isZModTorsor_baseChange


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.KeyOriginBC
namespace GlobalTheory.KeyOriginBC
theorem _root_.solution {B B₁ : Type} [CommRing B] [CommRing B₁] (β : B →+* B₁) (D : Type) [CommRing D] [Algebra B D]
    (q : ℕ) (hq : 0 < q) (act : Multiplicative (ZMod q) →* (D ≃ₐ[B] D))
    (h : GlobalTheory.KeyOriginCut.IsZTorsor B D q act) :
    GlobalTheory.KeyOriginCut.IsZTorsor B₁ (BC β D) q (bcAct β D q act) := by
  obtain ⟨act', hact', htor'⟩ := GlobalTheory.LocAcyc.isZModTorsor_baseChange B (Over β) D q hq act h
  have he : act' = bcAct' β D q act := by
    apply MonoidHom.ext; intro g
    apply AlgEquiv.ext; intro x
    induction x using TensorProduct.induction_on with
    | zero => simp
    | tmul b x => rw [hact']; simp [bcAct', Algebra.TensorProduct.congr_apply]
    | add x y hx hy => simp only [map_add, hx, hy]
  subst he
  exact htor'
end GlobalTheory.KeyOriginBC
