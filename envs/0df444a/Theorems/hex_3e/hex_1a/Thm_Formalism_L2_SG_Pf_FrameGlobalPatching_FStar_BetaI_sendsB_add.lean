-- Prove2me | Theorems.hex_3e.hex_1a.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_BetaI_sendsB_add
-- name    : Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI.sendsB_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T16:05:41.238258+00:00
-- url     : https://prove2.me/theorems/3e1a9b0b-f450-5453-b4bd-478bbea01759
-- title:
--   Beta I: sends B add
-- statement:
--   The Beta I construction uses the sends B add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIE.lean#L39-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/FStarBetaIE.lean#L39-L60

import Mathlib
import Definitions.hex_53.hex_0d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_SendsB
import Definitions.hex_36.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartialIsometryExtension
import Definitions.hex_f5.hex_ec.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBwdBetaS
import Definitions.hex_ee.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarMinors
import Definitions.hex_34.hex_a7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DetZhatSwapUnit
import Definitions.hex_55.hex_b1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarBetaIE
import Theorems.hex_77.hex_ca.Thm_PI_TCS_TrE_perp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated Formalism.L2.SG.Pf.ScalarFramePf
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open BwdCut BwdBetaCut BwdNP BetaI
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
open Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI
variable (p : PlF D) (γ : TermDef.Term D u u' F0 what₂) (F'₂ : LFlag (VS D) D.R.rS ((Tu D u' : ℕ) : D.host.E))
  (ψ : (locH Zd p).Wb (tLoc Zd p γ).f' ≃ₗ[(D.s.atP p).Ep] (locH Zd p).Wb (locF' Zd p F'₂))
  (β₀ : (VS D).V ≃ₗ[D.host.E] (VS D).V)

theorem Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.BetaI.sendsB_add {m₁ m₂ : (VS D).V}
    (h₁ : baseChange₂ D p m₁ ∈ (locH Zd p).perp ((locH Zd p).X (tLoc Zd p γ).f'))
    (h₂ : baseChange₂ D p m₂ ∈ (locH Zd p).perp ((locH Zd p).X (tLoc Zd p γ).f'))
    (k₁ : baseChange₂ D p (β₀ m₁) ∈ (locH Zd p).perp ((locH Zd p).X (locF' Zd p F'₂)))
    (k₂ : baseChange₂ D p (β₀ m₂) ∈ (locH Zd p).perp ((locH Zd p).X (locF' Zd p F'₂)))
    (s₁ : SendsB Zd p γ F'₂ ψ β₀ m₁) (s₂ : SendsB Zd p γ F'₂ ψ β₀ m₂) : SendsB Zd p γ F'₂ ψ β₀ (m₁ + m₂) := by sorry
