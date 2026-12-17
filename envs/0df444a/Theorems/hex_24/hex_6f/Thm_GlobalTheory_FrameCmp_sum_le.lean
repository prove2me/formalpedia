-- Prove2me | Theorems.hex_24.hex_6f.Thm_GlobalTheory_FrameCmp_sum_le
-- name    : GlobalTheory.FrameCmp.sum_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:13:08.897484+00:00
-- url     : https://prove2.me/theorems/246f7c6a-9525-5bf7-96a8-2da2d9397b74
-- title:
--   Frame Cmp: sum le
-- statement:
--   The Frame Cmp construction uses the sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameChangeTri.lean#L16-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FrameChangeTri.lean#L16-L24

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_6f.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumLeOfNonarch
import Definitions.hex_79.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameChangeTri
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FrameCmp
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ)

theorem GlobalTheory.FrameCmp.sum_le (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (f : ι → K) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i ∈ s, w (f i) ≤ c) : w (∑ i ∈ s, f i) ≤ c := by sorry
