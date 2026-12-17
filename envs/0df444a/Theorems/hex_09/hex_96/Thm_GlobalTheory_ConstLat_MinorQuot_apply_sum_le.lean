-- Prove2me | Theorems.hex_09.hex_96.Thm_GlobalTheory_ConstLat_MinorQuot_apply_sum_le
-- name    : GlobalTheory.ConstLat.MinorQuot.apply_sum_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T09:54:00.370536+00:00
-- url     : https://prove2.me/theorems/09966a76-9322-5159-b9d3-ca8bf25e5266
-- title:
--   Minor Quot: apply sum le
-- statement:
--   The Minor Quot construction uses the apply sum le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnMinorNormInequality.lean#L89-L96
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ColumnMinorNormInequality.lean#L89-L96

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_da.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColumnMinorNormInequality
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
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.MinorQuot
variable {K : Type} [Field K] (w : AbsoluteValue K ℝ) {n g : ℕ} (H : Matrix (Fin n) (Fin g) K)

theorem GlobalTheory.ConstLat.MinorQuot.apply_sum_le (hw : IsNonarchimedean w) {ι : Type} (s : Finset ι) (f : ι → K) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ a ∈ s, w (f a) ≤ r) : w (∑ a ∈ s, f a) ≤ r := by sorry
