-- Prove2me | Theorems.hex_2b.hex_e4.Thm_GlobalTheory_CovHt_Link_sum_neg_log_adic_abs_eq
-- name    : GlobalTheory.CovHt.Link.sum_neg_log_adic_abs_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T21:29:39.554409+00:00
-- url     : https://prove2.me/theorems/2be485a5-b519-55be-9777-7dce9503380a
-- title:
--   Link: sum neg log adic abs eq
-- statement:
--   The Link construction uses the sum neg log adic abs eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLogSumAndPrimeBound.lean#L10-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightLogSumAndPrimeBound.lean#L10-L22

import Mathlib
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeVolSlopeOfTendsto
import Definitions.hex_1e.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightLogSumAndPrimeBound
import Theorems.hex_db.hex_37.Thm_GlobalTheory_ZH_WeightBound_support

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovHt.Link GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.Cartier GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal
open GlobalTheory GlobalTheory.CovHt GlobalTheory.CovHt.Link

theorem GlobalTheory.CovHt.Link.sum_neg_log_adic_abs_eq (F : Type) [Field F] [NumberField F] (p : ℕ) (hp : p.Prime) :
    (Function.support fun v : HeightOneSpectrum (𝓞 F) =>
        -Real.log (NumberField.HeightOneSpectrum.adicAbv F v (p : F))).Finite ∧
      ∑ᶠ v : HeightOneSpectrum (𝓞 F), -Real.log (NumberField.HeightOneSpectrum.adicAbv F v (p : F)) =
        (Module.finrank ℚ F : ℝ) * Real.log p := by sorry
