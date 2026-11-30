-- Prove2me | Theorems.hex_0d.hex_5a.Thm_Formalism_L2_SG_LocalCountModules_LocCntCommon_coordW_comp
-- name    : Formalism.L2.SG.LocalCountModules.LocCntCommon.coordW_comp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T20:10:37.020133+00:00
-- url     : https://prove2.me/theorems/0d5acb61-cd72-5a49-ad7c-1ab923dcf551
-- title:
--   Loc Cnt Common: coord W comp
-- statement:
--   The Loc Cnt Common construction uses the coord W comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/MemPerpSpanIff.lean#L107-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/ThetaModuleTransport/HeadColumnCoordinates/SharpSpanCounting/MemPerpSpanIff.lean#L107-L117

import Definitions.hex_a8.hex_45.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_HSumRight
import Definitions.hex_6c.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_SharpSpanCounting_MemPerpSpanIff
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

theorem Formalism.L2.SG.LocalCountModules.LocCntCommon.coordW_comp {f₁ f₂ : Fin (r + 1) → V} (φ : H.Wb f₁ ≃ₗ[E] H.Wb f₂) (hφ : H.IsIsomW φ)
    (v₁ v₁' v₂ v₂' : V) (h₁ : v₁ ∈ H.perp (H.X f₁)) (h₁' : v₁' ∈ H.perp (H.X f₁))
    (h₂ : v₂ ∈ H.perp (H.X f₂)) (h₂' : v₂' ∈ H.perp (H.X f₂))
    (e : φ (H.mkW f₁ ⟨v₁, h₁⟩) = H.mkW f₂ ⟨v₂, h₂⟩) (e' : φ (H.mkW f₁ ⟨v₁', h₁'⟩) = H.mkW f₂ ⟨v₂', h₂'⟩)
    (w : H.Wb f₁) : coordW H f₂ v₂ v₂' h₂ h₂' (φ w) = coordW H f₁ v₁ v₁' h₁ h₁' w := by sorry
