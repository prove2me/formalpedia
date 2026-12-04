-- Prove2me | Theorems.hex_41.hex_6f.Thm_PositivityTheory_ThKG_LocalRamifiedLeviRestriction_fixk
-- name    : PositivityTheory.ThKG.LocalRamifiedLeviRestriction.fixk
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T12:13:54.685867+00:00
-- url     : https://prove2.me/theorems/416f6c8a-2d3b-5bcc-8020-f183034a1dfa
-- title:
--   Local Ramified Levi Restriction: fixk
-- statement:
--   The Local Ramified Levi Restriction construction uses the fixk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L163-L264
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LocalTheory/DixmierCommutants/ExistsInvar.lean#L163-L264

import Definitions.hex_2b.hex_21.Def_Development_WeilBound_CoreStatements_LocallyConstantCoinvariants_PfSurj
import Definitions.hex_b4.hex_94.Def_Development_WeilBound_ThetaLifts_LocalTheory_DixmierCommutants_ExistsInvar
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
open GlobalTheory.WeilM Filter Topology ValuativeRel Matrix PositivityTheory.KCo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {m n p : Type} [Fintype m] [Fintype n] [Fintype p]
variable [DecidableEq m] [DecidableEq n]

theorem PositivityTheory.ThKG.LocalRamifiedLeviRestriction.fixk [T2Space k] {Z : Submodule ℂ (Matrix m n k → ℂ)} {U₀ : Set (Matrix m n k)} (hU : Kil Z U₀) {X₀ : Matrix m n k}
    {P : Matrix m n k → Matrix m m k} {Q : Matrix m n k → Matrix n n k} (cP : ContinuousAt P X₀) (cQ : ContinuousAt Q X₀)
    (P₀ : P X₀ * P X₀ = P X₀) (Q₀ : Q X₀ * Q X₀ = Q X₀) {l : kˣ} (hl : valuation k (l : k) = 1) {c : ℂ} (hc : c ≠ 1)
    {B₀ : Set (Matrix m n k)} (hB : B₀ ∈ 𝓝 X₀)
    (h : ∀ X ∈ B₀, X ∈ U₀ ∨ (P X * P X = P X ∧ Q X * Q X = Q X ∧ P X * X = X * Q X ∧ ∀ Φ ∈ SB (Matrix m n k),
      (fun S : Matrix m n k => Φ (idp (P X) ((l⁻¹ : kˣ) - 1) * S * idp (Q X) (l - 1))) - c • Φ ∈ Z)) :
    ∃ B ∈ 𝓝 X₀, Kil Z B := by sorry
