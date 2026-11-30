-- Prove2me | Theorems.hex_1f.hex_8d.Thm_GlobalTheory_T_eq_zero_of_trace_form_skew_hermitian
-- name    : GlobalTheory.T.eq_zero_of_trace_form_skew_hermitian
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:26:19.12325+00:00
-- url     : https://prove2.me/theorems/1f8d3179-75d8-449a-9352-7888bb4d123a
-- title:
--   T: eq zero of trace form skew hermitian
-- statement:
--   The T construction uses the eq zero of trace form skew hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfTraceFormSkewHermitianStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqZeroOfTraceFormSkewHermitianStatement.lean#L8-L9

import Mathlib
import Definitions.hex_88.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTraceFormSkewHermitian
import Definitions.hex_2b.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TamagawaSpecialUnitary_320f37a25cd91d38
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_44.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTraceFormSkewHermitianStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.AdLat GlobalTheory.UCls GlobalTheory.SUVol ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up
open scoped ENNReal
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eq_zero_of_trace_form_skew_hermitian : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (G : Matrix (Fin r) (Fin r) E) (X : Matrix (Fin r) (Fin r) E), (∀ a b, cc (G a b) = G b a) → G.det ≠ 0 → X.trace = 0 → (∀ u w, herm G (X *ᵥ u) w + herm G u (X *ᵥ w) = 0) → (∀ Y : Matrix (Fin r) (Fin r) E, Y.trace = 0 → (∀ u w, herm G (Y *ᵥ u) w + herm G u (Y *ᵥ w) = 0) → (X * Y).trace = 0) → X = 0 := by sorry
