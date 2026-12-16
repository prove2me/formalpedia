-- Prove2me | Theorems.hex_27.hex_d5.Thm_GlobalTheory_Poinc_nnnorm_le_pow_of_mem_pow
-- name    : GlobalTheory.Poinc.nnnorm_le_pow_of_mem_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:04:02.84089+00:00
-- url     : https://prove2.me/theorems/27d51a65-e7fe-52b1-bd3f-13f886c0c06a
-- title:
--   Poinc: nnnorm le pow of mem pow
-- statement:
--   The Poinc construction uses the nnnorm le pow of mem pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratesOfCloseLocalEquationClassicalPoint.lean#L24-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GeneratesOfCloseLocalEquationClassicalPoint.lean#L24-L39

import Definitions.hex_03.hex_b4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonUnitAt
import Definitions.hex_d6.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GeneratesOfCloseLocalEquationClassicalPoint
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.ZH GlobalTheory.Poinc
open GlobalTheory.SiegelTor
noncomputable section
open GlobalTheory GlobalTheory.Poinc

theorem GlobalTheory.Poinc.nnnorm_le_pow_of_mem_pow {R K : Type} [CommRing R] [NormedField K] [IsUltrametricDist K] (v : R →+* K)
    (hv : ∀ r, ‖v r‖₊ ≤ 1) {I : Ideal R} {ρ : NNReal} (hI : ∀ c ∈ I, ‖v c‖₊ ≤ ρ) :
    ∀ k : ℕ, ∀ b ∈ I ^ k, ‖v b‖₊ ≤ ρ ^ k := by sorry
