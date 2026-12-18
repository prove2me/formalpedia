-- Prove2me | Theorems.hex_15.hex_98.Thm_GlobalTheory_OtherInterpLog_abs_psiOf_le
-- name    : GlobalTheory.OtherInterpLog.abs_psiOf_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T12:53:44.251776+00:00
-- url     : https://prove2.me/theorems/1598b96e-c767-5aba-9ec5-d13f782e2cca
-- title:
--   Other Interp Log: abs psi Of le
-- statement:
--   The Other Interp Log construction uses the abs psi Of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCorrectionLogGrowth.lean#L58-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GreenCorrectionLogGrowth.lean#L58-L107

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_e4.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ChgEqChgWith
import Definitions.hex_4e.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialLogGrowth
import Definitions.hex_19.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLeOfCompList
import Definitions.hex_7d.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GreenCorrectionLogGrowth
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
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open AlgebraicGeometry CategoryTheory Matrix GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm GlobalTheory.Cartier GlobalTheory.ProjVar
open GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.GradedCompare GlobalTheory.InterpMetricLog GlobalTheory.ArDegIndep
open scoped ENNReal Classical ComplexOrder
open GlobalTheory GlobalTheory.OtherInterpLog
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}

theorem GlobalTheory.OtherInterpLog.abs_psiOf_le : Hypotheses2 → HypothesesH → OnObj fun D O A T H h => ∀ x' : GlobalTheory.ShFam.ToroidalCompactificationData O.s, ∀ c : O.Y.Comp, ∃ C : ℝ,
    ∀ (u : Wt O.Y) (σ : Fin ((T.M c).n + 1)) (z : (T.M c).X σ), z ∉ (T.M c).Z σ → ∀ R : ℝ, 2 ≤ R →
      |psiOf h x' R u c σ z| ≤ C * ‖u‖ * Real.log ((T.M c).r σ z) := by sorry
