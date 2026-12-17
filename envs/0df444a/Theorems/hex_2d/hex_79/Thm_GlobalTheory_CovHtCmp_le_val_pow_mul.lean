-- Prove2me | Theorems.hex_2d.hex_79.Thm_GlobalTheory_CovHtCmp_le_val_pow_mul
-- name    : GlobalTheory.CovHtCmp.le_val_pow_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T07:50:22.55529+00:00
-- url     : https://prove2.me/theorems/2d79b35d-77d8-5a64-a867-a2a313d22383
-- title:
--   Cov Ht Cmp: le val pow mul
-- statement:
--   The Cov Ht Cmp construction uses the le val pow mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightAbsEntrySumNonneg.lean#L73-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/WeightAbsEntrySumNonneg.lean#L73-L79

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_96.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecZEqZeroOfGenVal
import Definitions.hex_2d.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEltPrescribedValuationsBalancedArchimedeanStatement
import Definitions.hex_06.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightAbsEntrySumNonneg
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.CovHtCmp
variable {K : Type} [Field K] [NumberField K]
variable {R : Type} [CommRing R] [Algebra K R] {la : HeightOneSpectrum (𝓞 K)} {v : R → EReal}

theorem GlobalTheory.CovHtCmp.le_val_pow_mul (hv : IsVal la v) {θ f : R} {a b : ℝ} (ha : (a : EReal) ≤ v θ) (hb : (b : EReal) ≤ v f) (k : ℕ) :
    ((k * a + b : ℝ) : EReal) ≤ v (θ ^ k * f) := by sorry
