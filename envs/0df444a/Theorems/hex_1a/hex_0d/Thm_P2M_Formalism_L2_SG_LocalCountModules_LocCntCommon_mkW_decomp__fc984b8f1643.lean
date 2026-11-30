-- Prove2me | Theorems.hex_1a.hex_0d.Thm_P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_mkW_decomp__fc984b8f1643
-- name    : P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_mkW_decomp__fc984b8f1643
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T03:56:42.66544+00:00
-- url     : https://prove2.me/theorems/1a0deba3-dcbb-5637-977c-134637972c42
-- title:
--   P2 M Formalism L2 SG Local Count Modules Loc Cnt Common mk W decomp  fc984b8f1643: P2 M Formalism L2 SG Local Count Modules Loc Cnt Common mk W decomp  fc984b8f1643
-- statement:
--   The P2 M Formalism L2 SG Local Count Modules Loc Cnt Common mk W decomp  fc984b8f1643 construction uses the P2 M Formalism L2 SG Local Count Modules Loc Cnt Common mk W decomp  fc984b8f1643 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/DlRSwapZero.lean#L87-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/DlRSwapZero.lean#L87-L94

import Definitions.hex_50.hex_e6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_OmPMemSpan
import Definitions.hex_d8.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_DlRSwapZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ea.hex_bf.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_omP_mem
import Theorems.hex_c5.hex_e6.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_z_mem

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

theorem P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_mkW_decomp__fc984b8f1643 (f f' : Fin (r + 1) → V) (T T' : F) (hF : Formalism.MainNotions.ThinScalesBound.FrameK H f T)
    (hF' : Formalism.MainNotions.ThinScalesBound.FrameK H f' T') (hD : IsUnit (H.Dl f f' (r + 1))) (hD0 : H.Dl f f' r = 0)
    (u : ↥(H.perp (H.X f'))) (hu : (u : V) ∈ Submodule.span E (Set.range (Sum.elim f f'))) :
    H.mkW f' u = H.h u (omP H f' f) • H.mkW f' ⟨f' (Fin.last r), z_mem H f' T' hF'⟩ +
      (H.h u (f' (Fin.last r)) + algebraMap F E T' * H.h u (omP H f' f)) •
        H.mkW f' ⟨omP H f' f, omP_mem H f' f (unit_swap H f f' hD)⟩ := by sorry

alias «Formalism».«L2».«SG».«LocalCountModules».«LocCntCommon».«mkW_decomp'» := P2M_Formalism_L2_SG_LocalCountModules_LocCntCommon_mkW_decomp__fc984b8f1643
