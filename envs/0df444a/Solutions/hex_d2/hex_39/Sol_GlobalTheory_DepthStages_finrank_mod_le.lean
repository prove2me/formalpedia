-- Prove2me | solution 1 for GlobalTheory.DepthStages.finrank_mod_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:00:45.407501+00:00
-- url     : https://prove2.me/submissions/6c6cc0a2-3ce9-4158-bf2f-b1eed139538c

import Mathlib
import Definitions.hex_4e.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_PeriodValuationTheory
import Definitions.hex_7b.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_WeightedSumBounds_WtSubOneLe
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_5c.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowAImports
import Definitions.hex_49.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TypicalCurvesTangentAndBasesStatement
import Definitions.hex_d0.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootExtractionLemmaSheafStatement
import Definitions.hex_2b.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GluedBlocksMulInvIntegralUnitDetStatement
import Definitions.hex_35.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootTrickFinsetCurvesBlockInverseStatement
import Definitions.hex_5e.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RebasedTypicalCurvesIsBasisStatement
import Definitions.hex_31.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanTangentOfTypeStatement
import Definitions.hex_8a.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFGLDepthStagesLowA
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.PGsh ReciprocityTheory.ChartRestriction.G.Sh
open GlobalTheory GlobalTheory.DepthStages
noncomputable section
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {d : ℕ}
namespace GlobalTheory.DepthStages
theorem _root_.solution {M : Type} [AddCommGroup M] [Module C M] (W : Submodule C M)
    (t : Finset M) (A : Set M) (hA : ∀ w ∈ A, w ∈ W ⊔ Submodule.span C (t : Set M)) :
    Module.finrank C (Submodule.span C (W.mkQ '' A)) ≤ t.card := by
  classical
  have h1 : Submodule.span C (W.mkQ '' A) ≤ Submodule.span C ((t.image W.mkQ : Finset _) : Set (M ⧸ W)) := by
    rw [Submodule.span_le]
    rintro _ ⟨w, hw, rfl⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := Submodule.mem_sup.1 (hA w hw)
    have hy0 : W.mkQ y = 0 := (Submodule.Quotient.mk_eq_zero W).2 hy
    rw [map_add, hy0, zero_add, Finset.coe_image, Submodule.span_image]
    exact Submodule.mem_map_of_mem hz
  have : Module.Finite C (Submodule.span C ((t.image W.mkQ : Finset _) : Set (M ⧸ W))) :=
    Module.Finite.span_of_finite C (Finset.finite_toSet _)
  exact (Submodule.finrank_mono h1).trans
    ((finrank_span_finset_le_card _).trans Finset.card_image_le)
end GlobalTheory.DepthStages
