-- Prove2me | Theorems.hex_19.hex_8c.Thm_ProbabilityTheory_IsKolmogorovProcess_ae_iSup_rpow_edist_div_lt_top
-- name    : ProbabilityTheory.IsKolmogorovProcess.ae_iSup_rpow_edist_div_lt_top
-- status  : Proved
-- author  : @WillR
-- created : 2026-11-28T03:17:08.369266+00:00
-- url     : https://prove2.me/theorems/198ce436-4871-5960-8209-ed8f6bd09ecd
-- title:
--   Probability Theory Is Kolmogorov Process: ae i Sup rpow edist div lt top
-- statement:
--   The source theorem `ProbabilityTheory.IsKolmogorovProcess.ae_iSup_rpow_edist_div_lt_top` is retained with its original mathematical proposition and hypotheses. Its formal statement is supplied from the certified source extraction.
-- source:
--   https://github.com/RemyDegenne/brownian-motion/blob/8fd8dc52830cdd07cf9cc8eadd533e284425fa6f/BrownianMotion/Continuity/KolmogorovChentsovInequality.lean#L383-L395

import Definitions.hex_a7.hex_db.Def_BrownianMotion_Continuity_IsKolmogorovProcess_F000_BM8fd8dc52
import Mathlib.Data.Set.FiniteExhaustion

/-
Copyright (c) 2025 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne
-/

/-!
# Kolmogorov-Chentsov theorem

-/


open MeasureTheory Filter
open Metric (HasCoveringExponent)
open scoped ENNReal NNReal Topology Asymptotics

section aux

end aux

open ProbabilityTheory

variable {T Ω E : Type*} {mΩ : MeasurableSpace Ω}
  {X : T → Ω → E} {c : ℝ≥0∞} {d p q : ℝ} {M β : ℝ≥0} {P : Measure Ω}
  {U : Set T}



variable [PseudoEMetricSpace T] [PseudoEMetricSpace E] [MeasurableSpace E] [BorelSpace E]

theorem ProbabilityTheory.IsKolmogorovProcess.ae_iSup_rpow_edist_div_lt_top
    (hT : HasCoveringExponent U c d)
    (hX : IsKolmogorovProcess X P p q M)
    (hc : c ≠ ∞) (hd_pos : 0 < d) (hdq_lt : d < q)
    (hβ_pos : 0 < β) (hβ_lt : β < (q - d) / p)
    {T' : Set T} (hT' : T'.Countable) (hT'U : T' ⊆ U) :
    ∀ᵐ ω ∂P, ⨆ (s : T') (t : T'), edist (X s ω) (X t ω) ^ p / edist s t ^ (β * p) < ∞ := by sorry
