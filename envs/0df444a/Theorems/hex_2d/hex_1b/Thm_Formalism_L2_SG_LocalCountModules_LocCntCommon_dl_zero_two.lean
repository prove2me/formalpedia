-- Prove2me | Theorems.hex_2d.hex_1b.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_dl_zero_two
-- name    : Formalism.L2.SG.LocalCountModules.LocCntCommon.dl_zero_two
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T13:52:57.880881+00:00
-- url     : https://prove2.me/theorems/2d1b02b7-3986-50e9-9c6c-4368185d6fa6
-- title:
--   Loc Cnt Common: dl zero two
-- statement:
--   The Loc Cnt Common construction uses the dl zero two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/Common.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/Common.lean#L76-L81

import Definitions.hex_6d.hex_c0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LsDatumACut
import Definitions.hex_13.hex_8f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_Common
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
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]

theorem Formalism.L2.SG.LocalCountModules.LocCntCommon.dl_zero_two {H : HermSp M V} {r : ℕ} {t₁ : Term V M r} {f₂ f₂' : Fin (r + 1) → V}
    {φ : H.Wb t₁.f ≃ₗ[E] H.Wb f₂} {φ' : H.Wb t₁.f' ≃ₗ[E] H.Wb f₂'} (hyp : LocalCountHypotheses H t₁ f₂ f₂' φ φ')
    (hD : H.Dl t₁.f t₁.f' r = 0) : H.Dl f₂ f₂' r = 0 := by sorry
