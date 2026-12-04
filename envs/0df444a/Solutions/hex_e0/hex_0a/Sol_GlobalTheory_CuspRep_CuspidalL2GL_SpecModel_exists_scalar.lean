-- Prove2me | solution 1 for GlobalTheory.CuspRep.CuspidalL2GL.SpecModel.exists_scalar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T16:20:11.459817+00:00
-- url     : https://prove2.me/submissions/ddfdd34f-110b-4f69-8852-154d8f0cdf2f

import Mathlib
import Definitions.hex_6b.hex_3a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspDiscreteDecompositionGL_cc6f76c3b871ab14
import Definitions.hex_65.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2AutomorphicCharacter
import Definitions.hex_cd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__NotIsFinitePartOfBot_411f8648bdf7f9f3
import Theorems.hex_0d.hex_2f.Thm_Formalism_L2_Host_IsDelta_unitary
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_df.hex_a1.Thm_GlobalTheory_AutMult_isIrrUnitary_rep
import Theorems.hex_8b.hex_c6.Thm_GlobalTheory_Mem_Chr_IsDelta_unitary
import Theorems.hex_ea.hex_7c.Thm_GlobalTheory_Published_JacquetShalikaRigidity_unitary
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.L2.Host
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult GlobalTheory.DiscreteSum GlobalTheory.UnitaryBC GlobalTheory.DiscSpec GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.IdeleCovolume
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.CuspRep.CuspidalL2GL.SpecModel
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
namespace GlobalTheory.CuspRep.CuspidalL2GL.SpecModel
theorem _root_.solution {G K : Type} [Group G] [TopologicalSpace G] [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] {ρ : G →* (K →L[ℂ] K)} (hu : GlobalTheory.OpTrace.IsUnitaryRep ρ) (hc : ∀ g h : G, g * h = h * g)
    {H : Submodule ℂ K} (hi : IsIrredSubrep ρ H) (g : G) : ∃ c : ℂ, ∀ F ∈ H, ρ g F = c • F := by
  have hπ := isIrrUnitary_rep hu hi
  have := hπ.complete
  have h1 : ContinuousLinearMap.id ℂ H ∈ homIn hi.1.rep hi.1.rep ⊤ := mem_homIn_top.2 fun _ _ => rfl
  have hT : hi.1.rep g ∈ homIn hi.1.rep hi.1.rep ⊤ := mem_homIn_top.2 fun k x =>
    DFunLike.congr_fun ((map_mul hi.1.rep g k).symm.trans ((congrArg _ (hc g k)).trans (map_mul hi.1.rep k g))) x
  refine ⟨be (hi.1.rep g) (.id ℂ H), fun F hF => congrArg Subtype.val
    (show hi.1.rep g ⟨F, hF⟩ = be (hi.1.rep g) (.id ℂ H) • ⟨F, hF⟩ from ext_inner_left ℂ fun y => ?_)⟩
  exact (inner_eq_be hπ hπ.unitary hT h1 _ y).trans (inner_smul_right _ _ _).symm
end GlobalTheory.CuspRep.CuspidalL2GL.SpecModel
