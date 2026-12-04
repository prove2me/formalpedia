-- Prove2me | solution 1 for GlobalTheory.Unfold.Inter.unip_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T12:41:45.835114+00:00
-- url     : https://prove2.me/submissions/0127f7bb-ecb9-47cc-b8e3-a7aa26c53b9c

import Mathlib
import Definitions.hex_67.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_PtMatIsUnit
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_38.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdapt
import Theorems.hex_cc.hex_7b.Thm_GlobalTheory_Unfold_Inter_Xa_le_X
import Theorems.hex_37.hex_54.Thm_GlobalTheory_Unfold_Inter_Stab_sub_Xa
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_Unfold_Inter_Stab_map_X
import Theorems.hex_79.hex_8b.Thm_GlobalTheory_Unfold_Inter_mem_orth

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.Inter
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace GlobalTheory.Unfold.Inter
theorem _root_.solution {s h : S.V ≃ₗ[E] S.V} (hi : s ∈ Formalism.HermitianLatticesTheory.isom S.hT) (hh : h ∈ Formalism.HermitianLatticesTheory.isom S.hT)
    {F : FlagG S r T} (hs : Stab s F) (M W : Submodule E S.V) (hc : IsCompl M W) (hX : F.X ≤ M)
    (hM : ∀ m ∈ M, h m = m) (hW : ∀ w ∈ W, h w = s w) (hMW : ∀ w ∈ W, ∀ m ∈ M, S.hT m w = 0)
    (hh2 : ∀ m ∈ M, (∀ x ∈ F.X, S.hT x m = 0) → s m - m ∈ F.X) : Unip F (h⁻¹ * s) := by
  have hM' : ∀ m ∈ M, h⁻¹ m = m := fun m hm => by
    rw [LinearEquiv.coe_inv, LinearEquiv.symm_apply_eq, hM m hm]
  refine ⟨mul_mem (inv_mem hh) hi, fun j x hx => ?_, fun x hx => ?_⟩
  · rw [LinearEquiv.mul_apply, hM' _ (hX (hs.map_X x (Xa_le_X F _ hx)))]
    exact hs.sub_Xa j x hx
  · rw [mem_orth] at hx
    have : x ∈ M ⊔ W := by rw [hc.sup_eq_top]; trivial
    obtain ⟨m, hm, w, hw, rfl⟩ := Submodule.mem_sup.mp this
    have hm2 : ∀ u ∈ F.X, S.hT u m = 0 := fun u hu => by
      have := hx u hu
      rwa [map_add, hMW w hw u (hX hu), add_zero] at this
    have h3 := hh2 m hm hm2
    have h4 : s m ∈ M := by
      have := M.add_mem (hX h3) hm
      rwa [sub_add_cancel] at this
    have h5 : h⁻¹ (s w) = w := by
      rw [LinearEquiv.coe_inv, LinearEquiv.symm_apply_eq, hW w hw]
    rw [LinearEquiv.mul_apply, map_add, map_add, hM' _ h4, h5, add_sub_add_right_eq_sub]
    exact h3
end GlobalTheory.Unfold.Inter
