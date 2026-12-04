-- Prove2me | Theorems.hex_26.hex_a8.Thm_GlobalTheory_ChosenHalf_overPl_unique
-- name    : GlobalTheory.ChosenHalf.overPl_unique
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:20:02.73448+00:00
-- url     : https://prove2.me/theorems/26a8d38a-d624-5aaf-89c6-6afa1bdda484
-- title:
--   Chosen Half: over Pl unique
-- statement:
--   The Chosen Half construction uses the over Pl unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChosenHalfSplitPlacesMeetsConjugatePairOnce.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ChosenHalfSplitPlacesMeetsConjugatePairOnce.lean#L30-L32

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_e8.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FiniteDimensionalForms
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevelStatement
import Definitions.hex_12.hex_70.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsSplitPlOfNotIsConjPl
import Definitions.hex_fe.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ComapRealSubfieldEqIffEqOrIsConjPlaceStatement
import Definitions.hex_bf.hex_55.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChosenHalfSplitPlacesMeetsConjugatePairOnce
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.ChosenHalf

theorem GlobalTheory.ChosenHalf.overPl_unique (D : D7) {P : PlE D.host} {v v' : HeightOneSpectrum (𝓞 (maximalRealSubfield D.host.E))}
    (h : NG.OverPl P v) (h' : NG.OverPl P v') : v = v' := by sorry
