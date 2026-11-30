-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG.decompU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:58:19.947445+00:00
-- url     : https://prove2.me/submissions/fa8cd9a4-1ef5-4307-8543-2c809095554c

import Definitions.hex_50.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_OmPMemSpan
import Definitions.hex_11.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_DecompU
import Theorems.hex_7a.hex_2b.Thm_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_mem_X_ofU
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_db.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_omP_f
import Theorems.hex_05.hex_75.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_h_z_omP
import Theorems.hex_af.hex_b1.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_mem_perpX_iff
import Theorems.hex_30.hex_dd.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_omP_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
namespace Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
private theorem h_sub_left' (x y z : V) : H.h (x - y) z = H.h x z - H.h y z := by
  rw [sub_eq_add_neg, H.h_add_left, ← neg_one_smul E y, H.h_smul_left]
  ring
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
end
end

set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
theorem _root_.solution (f f' : Fin (r + 1) → V) (T T' : F) (hF : Formalism.MainNotions.ThinScalesBound.FrameK H f T)
    (hF' : Formalism.MainNotions.ThinScalesBound.FrameK H f' T') (hD : IsUnit (H.Dl f f' (r + 1)))
    (hG : IsUnit (H.Dl f f' (r + 1) * M.L.cj (H.Dl f f' (r + 1)) -
      algebraMap F E (T * T') * (H.Dl f f' r * M.L.cj (H.Dl f f' r))))
    (u : V) (hu : u ∈ Submodule.span E (Set.range (Sum.elim f f'))) (hX : u ∈ H.perp (H.X f))
    (α β : E)
    (hα : α * (1 + algebraMap F E T * H.h (omP H f f') (omP H f f')) =
      H.h u (omP H f f') - H.h (omP H f f') (omP H f f') * H.h u (f (Fin.last r)))
    (hβ : β = H.h u (f (Fin.last r)) + algebraMap F E T * α) :
    u - (α • f (Fin.last r) + β • omP H f f') ∈ H.X f := by
  have hom'eq : H.om' f f' = H.Dl f f' (r + 1) • omP H f f' := by
    unfold omP
    rw [smul_smul, Ring.mul_inverse_cancel _ hD, one_smul]
  apply mem_X_ofU H f f' T T' hF hF' hD hG
  · refine Submodule.sub_mem _ hu (Submodule.add_mem _ (Submodule.smul_mem _ _ ?_)
      (Submodule.smul_mem _ _ (omP_mem_span H f f')))
    exact Submodule.subset_span ⟨Sum.inl (Fin.last r), rfl⟩
  · intro a
    rw [h_sub_left', HermSp.h_add_left, HermSp.h_smul_left, HermSp.h_smul_left,
      h_omP_f H f f' hD a]
    by_cases ha : a = Fin.last r
    · subst ha
      rw [if_pos rfl, hF.2, hβ]
      ring
    · rw [if_neg ha, hF.1 (Fin.last r) a (Or.inr ha)]
      obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.mpr ha
      rw [(mem_perpX_iff H f u).mp hX i]
      ring
  · have hw : H.h (u - (α • f (Fin.last r) + β • omP H f f')) (omP H f f') = 0 := by
      rw [h_sub_left', HermSp.h_add_left, HermSp.h_smul_left, HermSp.h_smul_left,
        h_z_omP H f f' hD, hβ]
      linear_combination -hα
    rw [hom'eq, HermSp.h_smul_left, H.h_herm _ (omP H f f'), hw, map_zero, mul_zero]
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
