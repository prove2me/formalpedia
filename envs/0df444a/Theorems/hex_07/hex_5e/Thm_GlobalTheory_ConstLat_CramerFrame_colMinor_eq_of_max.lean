-- Prove2me | Theorems.hex_07.hex_5e.Thm_GlobalTheory_ConstLat_CramerFrame_colMinor_eq_of_max
-- name    : GlobalTheory.ConstLat.CramerFrame.colMinor_eq_of_max
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T15:34:53.054723+00:00
-- url     : https://prove2.me/theorems/075e8a7e-5bb4-5940-b773-bb05f04ccd5f
-- title:
--   Cramer Frame: col Minor eq of max
-- statement:
--   The Cramer Frame construction uses the col Minor eq of max property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriangularChartMinorEquality.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TriangularChartMinorEquality.lean#L18-L26

import Mathlib
import Definitions.hex_21.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsNonarchimedeanW
import Definitions.hex_58.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullFrameRight
import Definitions.hex_fa.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FnEquivApply
import Definitions.hex_92.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColMinorEqSupMinors
import Definitions.hex_36.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinorsTriangularChangeInvariant
import Definitions.hex_45.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularMatricesValueMultiplicative
import Definitions.hex_19.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TriangularChartMinorEquality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open Formalism.BasicNotions GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Mean4O GlobalTheory.CoverNorm GlobalTheory.ShFam.Pad GlobalTheory.TrivFlag GlobalTheory.WholeFlag GlobalTheory.ConstLat GlobalTheory.WholeFlag.Glue GlobalTheory.ConstLat.CramerFrame
open scoped Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ConstLat GlobalTheory.ConstLat.CramerFrame

theorem GlobalTheory.ConstLat.CramerFrame.colMinor_eq_of_max {K : Type} [Field K] (w : AbsoluteValue K ℝ) {n g : ℕ} (M : Matrix (Fin n) (Fin g) K)
    (k : ℕ) (hk : k ≤ g) (σ : Fin k → Fin n) (h : ∀ τ, w (minorAt M k hk τ) ≤ w (minorAt M k hk σ))
    (S : Finset (Fin g)) (hS : ∀ l, l ∈ S ↔ (l : ℕ) < k) : colMinor w M S = w (minorAt M k hk σ) := by sorry
