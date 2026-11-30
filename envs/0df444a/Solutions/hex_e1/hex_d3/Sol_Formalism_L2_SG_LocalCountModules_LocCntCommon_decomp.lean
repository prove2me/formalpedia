-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.LocCntCommon.decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:39:08.251067+00:00
-- url     : https://prove2.me/submissions/769d6618-f0b7-45d2-85e6-7d6b0e1dce2c

import Definitions.hex_0b.hex_e9.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_AdjLast
import Definitions.hex_50.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_OmPMemSpan
import Theorems.hex_ad.hex_60.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_omP_omP
import Theorems.hex_05.hex_75.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_z_omP
import Theorems.hex_30.hex_dd.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_omP_mem_span
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_87.hex_3f.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_mem_X_of
import Theorems.hex_ea.hex_bf.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_omP_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.LocCntCommon
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.LocCntCommon
theorem _root_.solution (f f' : Fin (r + 1) → V) (T T' : F) (hF : Formalism.MainNotions.ThinScalesBound.FrameK H f T)
    (hF' : Formalism.MainNotions.ThinScalesBound.FrameK H f' T') (hD : IsUnit (H.Dl f f' (r + 1))) (hD0 : H.Dl f f' r = 0)
    (u : V) (hu : u ∈ Submodule.span E (Set.range (Sum.elim f f'))) (hX : u ∈ H.perp (H.X f))
    (α β : E) (hα : α = H.h u (omP H f f'))
    (hβ : β = H.h u (f (Fin.last r)) + algebraMap F E T * α) :
    u - (α • f (Fin.last r) + β • omP H f f') ∈ H.X f := by
  have hsubL : ∀ x x' y, H.h (x - x') y = H.h x y - H.h x' y := by
    intro x x' y
    rw [sub_eq_add_neg, H.h_add_left, ← neg_one_smul E x', H.h_smul_left]
    ring
  have hzo : H.h (f (Fin.last r)) (omP H f f') = 1 := h_z_omP H f f' hD
  have hoz : H.h (omP H f f') (f (Fin.last r)) = 1 := by
    rw [H.h_herm, hzo, map_one]
  have hoo : H.h (omP H f f') (omP H f f') = 0 := h_omP_omP H f f' T' hF' hD0
  have hwz : H.h (u - (α • f (Fin.last r) + β • omP H f f')) (f (Fin.last r)) = 0 := by
    rw [hsubL, H.h_add_left, H.h_smul_left, H.h_smul_left, hF.2, hoz, hβ]
    ring
  have hwo : H.h (u - (α • f (Fin.last r) + β • omP H f f')) (omP H f f') = 0 := by
    rw [hsubL, H.h_add_left, H.h_smul_left, H.h_smul_left, hzo, hoo, ← hα]
    ring
  have hom : H.om' f f' = H.Dl f f' (r + 1) • omP H f f' := by
    unfold omP
    rw [smul_smul, Ring.mul_inverse_cancel _ hD, one_smul]
  apply mem_X_of H f f' T T' hF hF' hD hD0
  · exact Submodule.sub_mem _ hu (Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span ⟨Sum.inl (Fin.last r), rfl⟩))
      (Submodule.smul_mem _ _ (omP_mem_span H f f')))
  · intro a
    by_cases ha : a = Fin.last r
    · subst ha
      exact hwz
    · obtain ⟨a', rfl⟩ := Fin.exists_castSucc_eq.2 ha
      have hxa : f a'.castSucc ∈ H.X f := Submodule.subset_span ⟨a', rfl⟩
      have e1 : H.h u (f a'.castSucc) = 0 := hX _ hxa
      have e2 : H.h (f (Fin.last r)) (f a'.castSucc) = 0 := hF.1 _ _ (Or.inr (Fin.castSucc_ne_last a'))
      have e3 : H.h (omP H f f') (f a'.castSucc) = 0 := (omP_mem H f f' hD) _ hxa
      rw [hsubL, H.h_add_left, H.h_smul_left, H.h_smul_left, e1, e2, e3]
      ring
  · rw [hom, H.h_smul_left, H.h_herm (u - (α • f (Fin.last r) + β • omP H f f')) (omP H f f'), hwo, map_zero,
      mul_zero]
end Formalism.L2.SG.LocalCountModules.LocCntCommon
