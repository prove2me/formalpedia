-- Prove2me | Theorems.hex_27.hex_ad.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_det_nhds
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.det_nhds
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T17:46:59.890261+00:00
-- url     : https://prove2.me/theorems/27ade4d8-56c9-51cd-9f18-5309e721b47f
-- title:
--   Local Ramified Levi Restriction: det nhds
-- statement:
--   The Local Ramified Levi Restriction construction uses the det nhds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/KilEmpty.lean#L42-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/KilEmpty.lean#L42-L44

import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
import Definitions.hex_a2.hex_88.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_SlopeTestRemainingChoices
import Definitions.hex_8b.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilObjectsInhabited
import Definitions.hex_87.hex_77.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_KilEmpty
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.LocalRamifiedLeviRestriction
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] [T2Space k]
  {n d d₁ : ℕ} (e : Fin d₁ ⊕ Bool ≃ Fin d) {W : Type} [AddCommGroup W] [Module ℂ W]

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.det_nhds {m : ℕ} {Y : Matrix (Fin n) (Fin m) k} {R : Matrix (Fin m) (Fin n) k} (h : Y * R = 1) :
    {X : Matrix (Fin n) (Fin m) k | (X * R).det ≠ 0} ∈ 𝓝 Y := by sorry
