-- Prove2me | Theorems.hex_18.hex_95.Thm_PI_LocCntLat_GE_hermSp_W0_eq_perp_span_range_MMfam
-- name    : PI.LocCntLat.GE.hermSp_W0_eq_perp_span_range_MMfam
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T14:07:22.838663+00:00
-- url     : https://prove2.me/theorems/1895e419-fc82-5240-855c-d6268a2514e8
-- title:
--   GE: herm Sp W0 eq perp span range MMfam
-- statement:
--   The GE construction uses the herm Sp W0 eq perp span range MMfam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueEtaPf.lean#L46-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/SharpDualSpans/GlueEtaPf.lean#L46-L51

import Definitions.hex_59.hex_3b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumAGlueCut
import Definitions.hex_66.hex_d2.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_LocGlue
import Definitions.hex_88.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SharpDualSpans_GlueEtaPf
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

theorem PI.LocCntLat.GE.hermSp_W0_eq_perp_span_range_MMfam (H : HermSp M V) {r : ℕ} (t : Term V M r) :
    H.W0 t.f t.f' = H.perp (Submodule.span E (Set.range (H.MMfam t))) := by sorry
