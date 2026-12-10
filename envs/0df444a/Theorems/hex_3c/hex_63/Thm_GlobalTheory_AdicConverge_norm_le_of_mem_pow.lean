-- Prove2me | Theorems.hex_3c.hex_63.Thm_GlobalTheory_AdicConverge_norm_le_of_mem_pow
-- name    : GlobalTheory.AdicConverge.norm_le_of_mem_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T12:46:08.100361+00:00
-- url     : https://prove2.me/theorems/3c638b6b-4097-59c2-82df-f76a5a26c1ff
-- title:
--   Adic Converge: norm le of mem pow
-- statement:
--   The Adic Converge construction uses the norm le of mem pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetEvaluationPowerSeries.lean#L88-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/JetEvaluationPowerSeries.lean#L88-L110

import Mathlib
import Definitions.hex_9c.hex_b3.Def_Development_AbelianVarietyTheory_Counterexamples_LevelGroupExamples_JetTruncNotInjective
import Definitions.hex_25.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RosLevel
import Definitions.hex_e3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_JetEvaluationPowerSeries
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR (pGl fGl)
open Formalism.L2.Pj GlobalTheory.RayEv GlobalTheory.FormalPoint GlobalTheory.AdicColimit GlobalTheory.RayEv.Transport
open GlobalTheory.TorusInvariance (wVal)
open GlobalTheory.EndRosati (push)
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdicConverge
open MvPolynomial Formalism.L2.Pj
variable {C : Type} [NontriviallyNormedField C] [IsUltrametricDist C] {R : Type} [CommRing R] (f : R →+* C)

theorem GlobalTheory.AdicConverge.norm_le_of_mem_pow {I : Ideal R} (hI : I.FG) (hf1 : ∀ r, ‖f r‖ ≤ 1) (hfI : ∀ r ∈ I, ‖f r‖ < 1) :
    ∃ q : ℝ, 0 ≤ q ∧ q < 1 ∧ ∀ k : ℕ, ∀ a ∈ I ^ k, ‖f a‖ ≤ q ^ k := by sorry
