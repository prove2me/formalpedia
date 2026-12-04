-- Prove2me | Theorems.hex_2d.hex_f1.Thm_GlobalTheory_CycClosure_clC_mono
-- name    : GlobalTheory.CycClosure.clC_mono
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:25:22.14032+00:00
-- url     : https://prove2.me/theorems/2df1a8c2-ad81-5936-93cd-40a99d8ecfbd
-- title:
--   Cyc Closure: cl C mono
-- statement:
--   The Cyc Closure construction uses the cl C mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCyclotomicUnramifiedCompletedIntegers.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsCyclotomicUnramifiedCompletedIntegers.lean#L45-L47

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegersCompletion
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureAdjoinUnitBallCoeffBoundStatement
import Definitions.hex_73.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCyclotomicUnramifiedCompletedIntegers
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CycClosure
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.CycClosure.clC_mono {F G : IntermediateField ℚ_[l] (PadicAlgCl l)} (h : F ≤ G) {x : ℂ_[l]}
    (hx : x ∈ clC l F) : x ∈ clC l G := by sorry
