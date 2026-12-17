-- Prove2me | Theorems.hex_1c.hex_e0.Thm_GlobalTheory_CovHt_minkowskiBound_eq_absNorm_mul
-- name    : GlobalTheory.CovHt.minkowskiBound_eq_absNorm_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:45:15.4925+00:00
-- url     : https://prove2.me/theorems/1ce04626-bed9-5621-b089-57d5a46a9a66
-- title:
--   Cov Ht: minkowski Bound eq abs Norm mul
-- statement:
--   The Cov Ht construction uses the minkowski Bound eq abs Norm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEltPrescribedValuationsBalancedArchimedean.lean#L43-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEltPrescribedValuationsBalancedArchimedean.lean#L43-L48

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_04.hex_2c.Def_GroundTheory_GlobalFields_IdeleGroups_ClassGroup
import Definitions.hex_2b.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEltPrescribedValuationsBalancedArchimedean
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CovHt
open NumberField.InfinitePlace NumberField.mixedEmbedding
open scoped nonZeroDivisors

theorem GlobalTheory.CovHt.minkowskiBound_eq_absNorm_mul {K : Type} [Field K] [NumberField K] (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    minkowskiBound K I = ENNReal.ofReal (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ) *
      minkowskiBound K 1 := by sorry
