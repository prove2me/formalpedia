-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.openEmb
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T15:01:01.062568+00:00
-- url     : https://prove2.me/submissions/7f1b1cfb-807c-4a88-a088-91ee1c7f2535

import Definitions.hex_dd.hex_68.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ArchSlice
import Definitions.hex_6e.hex_72.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_DictHaar
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsLatticeFrameIsMajorantFrame
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_29.hex_83.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_TracePiReal
import Theorems.hex_6c.hex_64.Thm_PositivityTheory_ThKG_Loc_Bump_cont_pi
import Theorems.hex_23.hex_04.Thm_PositivityTheory_ThKG_Loc_Bump_cont_un
import Theorems.hex_67.hex_b6.Thm_PositivityTheory_ThKG_Loc_Bump_pi_ne
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open GlobalTheory.Doubling
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution (h : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) :
    IsOpenEmbedding (fun (l : idAt E (evI F)) w => piInf (τ w) (l.1 : AE F E)) ∧
      Set.range (fun (l : idAt E (evI F)) w => piInf (τ w) (l.1 : AE F E)) = {c | ∀ w, c w ≠ 0} := by
  let e : idAt E (evI F) ≃ₜ {c : InfinitePlace F → ℂ // ∀ w, c w ≠ 0} :=
    { toFun := fun l => ⟨fun w => piInf (τ w) (l.1 : AE F E), fun w => pi_ne _ _⟩
      invFun := un h τ
      left_inv := fun l => Subtype.ext (Units.ext (ext_at h τ
        (fun v => (fin_uv h τ _ v).trans (congrArg Units.val (at_unit_iff.1 (mem_idAt.1 l.2) v)).symm) fun w => pi_uv h τ _ w))
      right_inv := fun c => Subtype.ext (funext fun w => pi_uv h τ _ w)
      continuous_toFun := Continuous.subtype_mk (continuous_pi fun w =>
        (cont_pi (τ w)).comp (Units.continuous_val.comp continuous_subtype_val)) _
      continuous_invFun := cont_un h τ }
  have ho : IsOpen {c : InfinitePlace F → ℂ | ∀ w, c w ≠ 0} := by
    rw [Set.setOf_forall]
    exact isOpen_iInter_of_finite fun w => isOpen_ne_fun (continuous_apply w) continuous_const
  refine ⟨ho.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding, Set.ext fun c => ⟨?_, fun hc => ⟨un h τ ⟨c, hc⟩, ?_⟩⟩⟩
  · rintro ⟨l, rfl⟩ w; exact pi_ne _ _
  · exact funext fun w => pi_uv h τ _ w
end PositivityTheory.ThKG.Loc.Bump
