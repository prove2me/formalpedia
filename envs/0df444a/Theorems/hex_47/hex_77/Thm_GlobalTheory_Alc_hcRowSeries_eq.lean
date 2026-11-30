-- Prove2me | Theorems.hex_47.hex_77.Thm_GlobalTheory_Alc_hcRowSeries_eq
-- name    : GlobalTheory.Alc.hcRowSeries_eq
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:13:43.437027+00:00
-- url     : https://prove2.me/theorems/47774fe7-6854-529a-bad2-18c088a3cb8a
-- title:
--   Alc: hc Row Series eq
-- statement:
--   The Alc construction uses the hc Row Series eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TraceEPowerHighestWeightValueGeneratingSeries.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/TraceEPowerHighestWeightValueGeneratingSeries.lean#L35-L42

import Definitions.hex_88.hex_09.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_GoodTopBot
import Definitions.hex_0e.hex_6f.Def_Development_AbelianVarietyTheory_PublishedTheorems_GlobalTheta_WeylDualWeylLatticesAgreeOfLowestAlcove
import Definitions.hex_50.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TraceEPowerHighestWeightValueGeneratingSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.GradedWeylDivisibility Formalism.BasicNotions GlobalTheory.Alc
open GlobalTheory GlobalTheory.Alc

theorem GlobalTheory.Alc.hcRowSeries_eq (R : Type) [CommRing R] (N : ℕ) (μ : Fin N → R) (i : Fin N) :
    (1 - PowerSeries.C (shift R μ i) * PowerSeries.X) * hcRowSeries R μ i =
      1 - PowerSeries.X * ∑ j ∈ Finset.univ.filter (fun j => i < j), hcRowSeries R μ j := by sorry
