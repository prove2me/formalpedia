-- Prove2me | solution 1 for P2M_GlobalTheory_DetEqv_Transl_transl_mem__2df87752be0c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:52.10149+00:00
-- url     : https://prove2.me/submissions/61b7454e-7128-46b3-8254-f0f78fc3fefc

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_4e.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VanishAt
import Definitions.hex_48.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TranslationInvariantSchwartzBruhatMapFactorsInte
import Definitions.hex_27.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MapEqZeroOfFiberIntegral
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel GlobalTheory.SplitWeil GlobalTheory.SplitWeil.HaarFactor
open scoped Topology
noncomputable section
open GlobalTheory GlobalTheory.DetEqv GlobalTheory.DetEqv.Transl
variable {A Z : Type*} [TopologicalSpace Z] [AddCommGroup A] [TopologicalSpace A]
variable [IsTopologicalAddGroup A]
namespace GlobalTheory.DetEqv.Transl
theorem _root_.solution {G : A × Z → ℂ} (hG : G ∈ SB (A × Z)) (c : A) :
    (fun y : A × Z => G (y.1 - c, y.2)) ∈ SB (A × Z) := by
  refine ⟨hG.1.comp_continuous (by fun_prop), ?_⟩
  exact hG.2.comp_homeomorph ((Homeomorph.subRight c).prodCongr (Homeomorph.refl Z))
end GlobalTheory.DetEqv.Transl
