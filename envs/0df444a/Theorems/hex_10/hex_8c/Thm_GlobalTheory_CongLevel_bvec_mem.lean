-- Prove2me | Theorems.hex_10.hex_8c.Thm_GlobalTheory_CongLevel_bvec_mem
-- name    : GlobalTheory.CongLevel.bvec_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:14:40.679252+00:00
-- url     : https://prove2.me/theorems/108c983c-6bb6-5912-8d21-becc21f80598
-- title:
--   Cong Level: bvec mem
-- statement:
--   The Cong Level construction uses the bvec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemParahoricOfTrivialReduction.lean#L135-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemParahoricOfTrivialReduction.lean#L135-L144

import Mathlib
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_0a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemParahoricOfTrivialReduction
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
noncomputable section
open GlobalTheory GlobalTheory.CongLevel
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)

theorem GlobalTheory.CongLevel.bvec_mem (hq : (q : E) ≠ 0) (N : ℕ) (e : ℕ → ℤ) (f : ℕ) :
    ((q : E) ^ e f) • Loc.eN E N f ∈ LocE.sclLat P q N e := by sorry
