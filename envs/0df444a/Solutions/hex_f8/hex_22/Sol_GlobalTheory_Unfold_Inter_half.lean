-- Prove2me | solution 1 for GlobalTheory.Unfold.Inter.half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:51:23.786241+00:00
-- url     : https://prove2.me/submissions/f46721da-c5d3-4653-8dcc-b6f5eeb2c1d2

import Mathlib
import Definitions.hex_67.hex_44.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_PtMatIsUnit
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_38.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueIsometryFixingBothFramesOfFrameAdapt
import Theorems.hex_ce.hex_55.Thm_GlobalTheory_Unfold_Inter_pair_apply
import Theorems.hex_26.hex_5a.Thm_GlobalTheory_Unfold_Inter_pair_comb
import Theorems.hex_cc.hex_7b.Thm_GlobalTheory_Unfold_Inter_Xa_le_X
import Theorems.hex_3b.hex_61.Thm_GlobalTheory_Unfold_Inter_X_le_range
import Theorems.hex_9b.hex_6a.Thm_GlobalTheory_Unfold_Inter_Stab_sub_comb
import Theorems.hex_02.hex_8b.Thm_GlobalTheory_Unfold_Inter_surj_of_stable
import Theorems.hex_d8.hex_ea.Thm_GlobalTheory_Unfold_Inter_Stab_map_X
import Theorems.hex_2d.hex_46.Thm_GlobalTheory_Unfold_Inter_X_orth_comb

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
theorem _root_.solution {s : S.V ≃ₗ[E] S.V} (hi : s ∈ Formalism.HermitianLatticesTheory.isom S.hT) {F : FlagG S r T} {F' : FlagG S r T'}
    (hD : (Zhat F F').det ≠ 0) (hs : Stab s F) (hs' : Stab s F') (c c' : Fin (r + 1) → E)
    (ho : ∀ x ∈ F.X, S.hT x (comb F c + comb F' c') = 0) :
    s (comb F c + comb F' c') - (comb F c + comb F' c') ∈ F.X := by
  have h1 : ∀ x ∈ F.X, S.hT x (comb F' c') = 0 := fun x hx => by
    have := ho x hx
    rwa [map_add, X_orth_comb F x hx, zero_add] at this
  have h2 : ∀ x ∈ F.X, S.hT x (s (comb F' c')) = 0 := fun x hx => by
    obtain ⟨x0, hx0, rfl⟩ := surj_of_stable s _ hs.map_X x hx
    rw [hi]; exact h1 x0 hx0
  obtain ⟨d, hd⟩ := X_le_range F' (hs'.sub_comb _ ⟨c', rfl⟩)
  have h3 : (Zhat F F').mulVec d = 0 := by
    rw [← pair_comb, hd]
    ext a
    have h4 := h2 _ (Xa_le_X F _ (hs a))
    rw [map_sub, LinearMap.sub_apply, hi] at h4
    rw [pair_apply, map_sub, Pi.zero_apply]
    linear_combination -h4
  have h5 : d = 0 := Matrix.eq_zero_of_mulVec_eq_zero hD h3
  rw [h5, map_zero] at hd
  have e : s (comb F c + comb F' c') - (comb F c + comb F' c') =
      (s (comb F c) - comb F c) + (s (comb F' c') - comb F' c') := by
    rw [map_add]; abel
  rw [e, ← hd, add_zero]
  exact hs.sub_comb _ ⟨c, rfl⟩
end GlobalTheory.Unfold.Inter
