-- Prove2me | Theorems.hex_1e.hex_c4.Thm_Formalism_L2_SG_Pf_PCount_BI_card_isoT_congr
-- name    : Formalism.L2.SG.Pf.PCount.BI.card_isoT_congr
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T17:07:36.147596+00:00
-- url     : https://prove2.me/theorems/1ec42d7e-3e0b-5b01-bcf8-b6a31cdd7ba6
-- title:
--   BI: card iso T congr
-- statement:
--   The BI construction uses the card iso T congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PcBridgeA.lean#L364-L392
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/PcBridgeA.lean#L364-L392

import Mathlib
import Definitions.hex_a6.hex_58.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcBridgeA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.PCount.BI
open Submodule
variable {E : Type} [CommRing E] (R : Subring E)
variable {R}
variable {A₁ A₂ B₁ B₂ : Type} [AddCommGroup A₁] [Module R A₁] [AddCommGroup A₂] [Module R A₂]
  [AddCommGroup B₁] [Module R B₁] [AddCommGroup B₂] [Module R B₂]
  {a₁ : A₁} {a₂ : A₂} {b₁ : B₁} {b₂ : B₂} {la₁ : A₁ →ₗ[R] Qt R} {la₂ : A₂ →ₗ[R] Qt R}
  {lb₁ : B₁ →ₗ[R] Qt R} {lb₂ : B₂ →ₗ[R] Qt R}

theorem Formalism.L2.SG.Pf.PCount.BI.card_isoT_congr (θ₁ : IsoT R a₁ b₁ la₁ lb₁) (θ₂ : IsoT R a₂ b₂ la₂ lb₂) :
    Nat.card (IsoT R a₁ a₂ la₁ la₂) = Nat.card (IsoT R b₁ b₂ lb₁ lb₂) := by sorry
