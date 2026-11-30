-- Prove2me | Theorems.hex_29.hex_33.Thm_GroundTheory_Automorphic_Sobolev_pdT_snoc
-- name    : GroundTheory.Automorphic.Sobolev.pdT_snoc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:07:37.054343+00:00
-- url     : https://prove2.me/theorems/2933d15a-e57c-4c3c-979c-533486b61ebc
-- title:
--   Sobolev: pd T snoc
-- statement:
--   The Sobolev construction uses the pd T snoc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L60-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/PartialDifferential/AnalyticHypoCalc.lean#L60-L67

import Mathlib
import Definitions.hex_5f.hex_f4.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoBasic
import Definitions.hex_ed.hex_d0.Def_GroundTheory_AutomorphicForms_PartialDifferential_AnalyticHypoCalc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.Sobolev
open scoped ContDiff
noncomputable section
variable {n : ℕ}
local notation "𝔼" => EuclideanSpace ℝ (Fin n)

theorem GroundTheory.Automorphic.Sobolev.pdT_snoc {f : 𝔼 → ℂ} (hf : ContDiff ℝ ∞ f) {k : ℕ} (J : Fin k → Fin n) (i : Fin n) :
    pdT (Fin.snoc J i) f = pdT J (pd i f) := by sorry
