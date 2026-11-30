-- Prove2me | solution 1 for P2M_Formalism_L2_SG_LocalCountModules_UnitaryGroupMassFormula_LocCntUG_h_om__f_U_8680b0f3bb2e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:36:52.699358+00:00
-- url     : https://prove2.me/submissions/bd53b923-a3e7-4f9a-884b-fcb7bd86f266

import Definitions.hex_50.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_OmPMemSpan
import Definitions.hex_11.hex_41.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_DecompU
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_39.hex_c9.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_adj_last


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
variable {r : ℕ}
namespace Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
theorem _root_.solution (f f' : Fin (r + 1) → V) (T' : F) (hF' : Formalism.MainNotions.ThinScalesBound.FrameK H f' T') (b : Fin (r + 1)) :
    H.h (H.om' f f') (f' b) = if b = Fin.last r then -algebraMap F E T' * H.Dl f f' r else 0 := by
  unfold HermSp.om'
  rw [h_sum_left]
  obtain ⟨h0, hl⟩ := hF'
  split_ifs with hb
  · subst hb
    rw [Finset.sum_eq_single (Fin.last r)]
    · rw [hl, adj_last]
      ring
    · intro c _ hc
      rw [h0 c (Fin.last r) (Or.inl hc), mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · apply Finset.sum_eq_zero
    intro c _
    rw [h0 c b (Or.inr hb), mul_zero]
end Formalism.L2.SG.LocalCountModules.UnitaryGroupMassFormula.LocCntUG
