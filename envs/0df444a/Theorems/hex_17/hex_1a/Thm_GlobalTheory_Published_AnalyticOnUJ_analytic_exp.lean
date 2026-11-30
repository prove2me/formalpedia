-- Prove2me | Theorems.hex_17.hex_1a.Thm_GlobalTheory_Published_AnalyticOnUJ_analytic_exp
-- name    : GlobalTheory.Published.AnalyticOnUJ.analytic_exp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T16:07:49.78208+00:00
-- url     : https://prove2.me/theorems/171a284f-bf87-5626-a462-dfa72dfa5988
-- title:
--   Analytic On UJ: analytic exp
-- statement:
--   The Analytic On UJ construction uses the analytic exp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HarishChandraModulesOn.lean#L103-L118
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/TwistedTraceFormula/HarishChandraModulesOn.lean#L103-L118

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_be.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContDiffSetIntegralNat
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ContDiff
open GlobalTheory GlobalTheory.Published
open Formalism.BasicNotions.TH (GrpData URep GKMod KFin Smooth ProvA)
open Formalism.MainNotions.SchurIrreducible (IrrU IsHCMod AdmGK IrrGK admQ5)
open Formalism.MainNotions.S (IsURepOn IsIrredOn IsKFin UJset)
variable {n : ℕ} {ε : Fin n → Bool}
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

theorem GlobalTheory.Published.AnalyticOnUJ.analytic_exp {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Matrix (Fin n) (Fin n) ℂ → E} (hf : AnalyticOnUJ ε f) {g X : Matrix (Fin n) (Fin n) ℂ}
    (hg : g ∈ UJset ε) (hX : Formalism.REAL.inG ε X) (t₀ : ℝ) :
    AnalyticAt ℝ (fun t : ℝ => f (g * NormedSpace.exp (t • X))) t₀ := by sorry
