-- Prove2me | solution 1 for PI.LocCntLat.GE.hermitian_span_orthogonal_W0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:06:21.147652+00:00
-- url     : https://prove2.me/submissions/7cfd9cb8-5088-48db-8276-79fa6350cfd8

import Definitions.hex_59.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAGlueCut
import Definitions.hex_66.hex_d2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlue
import Definitions.hex_88.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueEtaPf
import Theorems.hex_18.hex_95.Thm_PI_LocCntLat_GE_hermSp_W0_eq_perp_span_range_MMfam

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
open PI PI.LocCntLat PI.LocCntLat.GE
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
namespace PI.LocCntLat.GE
theorem _root_.solution (H : HermSp M V) {r : ℕ} (t : Term V M r) {m n : V}
    (hm : m ∈ Submodule.span E (Set.range (H.MMfam t))) (hn : n ∈ H.W0 t.f t.f') : H.h m n = 0 := by
  have hn' : n ∈ H.perp (Submodule.span E (Set.range (H.MMfam t))) := by
    rw [← hermSp_W0_eq_perp_span_range_MMfam H t]
    exact hn
  rw [H.h_herm n m, hn' m hm, map_zero]
end PI.LocCntLat.GE
