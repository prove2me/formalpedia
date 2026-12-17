-- Prove2me | Theorems.hex_33.hex_3d.Thm_GlobalTheory_BdFnCompare_exists_log_r_le
-- name    : GlobalTheory.BdFnCompare.exists_log_r_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T21:23:35.257+00:00
-- url     : https://prove2.me/theorems/333d3f25-3348-543d-9020-ac749646718e
-- title:
--   Bd Fn Compare: exists log r le
-- statement:
--   The Bd Fn Compare construction uses the exists log r le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeOfCompList.lean#L122-L134
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLeOfCompList.lean#L122-L134

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeOfCompList
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.ShFam
open scoped Topology
open GlobalTheory GlobalTheory.BdFnCompare
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}

theorem GlobalTheory.BdFnCompare.exists_log_r_le (x x' : ToroidalCompactificationData s) : ∃ L : ℝ, 1 ≤ L ∧ ∀ (σ : κ.c.F →+* ℂ) (y : CxPts (genStr s.T.Z) σ),
    ¬ LiesIn y (genBd s.T.Z) → Real.log (x'.r σ y) ≤ L * Real.log (x.r σ y) := by sorry
