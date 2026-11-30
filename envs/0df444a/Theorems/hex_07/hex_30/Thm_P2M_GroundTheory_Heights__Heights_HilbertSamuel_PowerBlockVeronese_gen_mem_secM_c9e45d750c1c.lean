-- Prove2me | Theorems.hex_07.hex_30.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_gen_mem_secM_c9e45d750c1c
-- name    : P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_gen_mem_secM_c9e45d750c1c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T12:00:59.354755+00:00
-- url     : https://prove2.me/theorems/0730a0bd-1e62-5801-9e57-d5f9059029c0
-- title:
--   P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese gen mem sec M c9e45d750c1c: P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese gen mem sec M c9e45d750c1c
-- statement:
--   The P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese gen mem sec M c9e45d750c1c construction uses the P2 M Ground Theory Heights  Heights Hilbert Samuel Power Block Veronese gen mem sec M c9e45d750c1c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L155-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/HilbertSamuel/PPowerBlockVeronese.lean#L155-L189

import Mathlib
import Definitions.hex_5e.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsPowerBlockVeronese
import Definitions.hex_6d.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PPowerBlockVeronese
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.PowerBlockVeronese
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
variable [DecidableEq K]

theorem P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_gen_mem_secM_c9e45d750c1c {y : (Σ k, ι k) → Ω} {a : K → ℤ} {q r : ℕ} {w : Fin q → Ω} {d : Fin r → ℕ}
    {e : Fin r → Ω} {m N : ℕ} {v : Fin N → Ω} (hw : ∀ j, w j ∈ chartLat y a 1) (hd : ∀ i, d i ≤ m)
    (hbase : ∀ i (μ : Fin q → ℕ), d i + ∑ j, μ j = m → e i * ∏ j, w j ^ μ j ∈ Set.range v)
    (hfull : chartLat y a m ≤ AddSubgroup.closure (Set.range v)) :
    ∀ n, 1 ≤ n → ∀ i (μ : Fin q → ℕ), d i + ∑ j, μ j = m * n →
      e i * ∏ j, w j ^ μ j ∈ secM (addBlock y v) (blockDeg (none : Option K) n) := by sorry

alias «GroundTheory».«Heights₂».«Heights».«HilbertSamuel».«PowerBlockVeronese».«gen_mem_secM» := P2M_GroundTheory_Heights__Heights_HilbertSamuel_PowerBlockVeronese_gen_mem_secM_c9e45d750c1c
