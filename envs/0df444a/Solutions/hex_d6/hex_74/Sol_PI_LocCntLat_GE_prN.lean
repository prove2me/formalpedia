-- Prove2me | solution 1 for PI.LocCntLat.GE.prN
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:49:41.048967+00:00
-- url     : https://prove2.me/submissions/accadd50-4293-4682-afd3-082f360a4a1d

import Definitions.hex_59.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAGlueCut
import Definitions.hex_66.hex_d2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlue
import Definitions.hex_88.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueEtaPf
import Theorems.hex_18.hex_95.Thm_PI_LocCntLat_GE_hermSp_W0_eq_perp_span_range_MMfam
import Theorems.hex_9c.hex_52.Thm_PI_LocCntLat_GE_isCompl_MM
import Theorems.hex_34.hex_c4.Thm_PI_LocCntLat_GE_MMo_le
import Theorems.hex_29.hex_fb.Thm_PI_LocCntLat_GE_mem_spanE_of_mem_MMo
import Theorems.hex_aa.hex_af.Thm_PI_LocCntLat_GE_hermitian_W0_orthogonal_span
import Theorems.hex_50.hex_98.Thm_PI_LocHerm_Glue_sub_proj_mem
import Theorems.hex_24.hex_9d.Thm_local_hermitian_glue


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
theorem _root_.solution (hOK : M.OK) (H : HermSp M V) {r : ℕ} (t : Term V M r) (hg : H.IsGeneric t)
    (w : V) (hw : w ∈ ThSharp H t (ThL H t)) :
    ∃ m ∈ MMsharp H t, m + w ∈ t.abelian₂ := by
  have hU := isCompl_MM H t hg
  obtain ⟨-, h2⟩ := local_hermitian_glue F E M hOK V H t.abelian₂ hg.1.1 _ hU
  have hwp : w ∈ H.perp (Submodule.span E (Set.range (H.MMfam t))) := by
    rw [← hermSp_W0_eq_perp_span_range_MMfam H t]
    exact hw.1
  obtain ⟨x, hx, hxw⟩ := (h2 w hwp).2 (fun y hy hyp => hw.2 y ⟨hy, by
    show y ∈ H.W0 t.f t.f'
    rw [hermSp_W0_eq_perp_span_range_MMfam H t]
    exact hyp⟩)
  have hmU : x - w ∈ Submodule.span E (Set.range (H.MMfam t)) := by
    rw [← hxw]
    exact PI.LocHerm.Glue.sub_proj_mem hU.symm x
  refine ⟨x - w, ⟨hmU, fun m' hm' => ?_⟩, by convert hx using 1; abel⟩
  have e := H.h_add_left (x - w) w m'
  rw [sub_add_cancel, hermitian_W0_orthogonal_span H t (mem_spanE_of_mem_MMo H t hm') hw.1, add_zero] at e
  rw [← e]
  exact (hg.1.1.2.2 x).1 hx m' (MMo_le H t hg hm')
end PI.LocCntLat.GE
