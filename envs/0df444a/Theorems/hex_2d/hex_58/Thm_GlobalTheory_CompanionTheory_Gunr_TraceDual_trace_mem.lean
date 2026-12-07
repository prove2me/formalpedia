-- Prove2me | Theorems.hex_2d.hex_58.Thm_GlobalTheory_CompanionTheory_Gunr_TraceDual_trace_mem
-- name    : GlobalTheory.CompanionTheory.Gunr.TraceDual.trace_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:28:06.588375+00:00
-- url     : https://prove2.me/theorems/2d58ca01-b4f3-50ba-8460-92982f12efe5
-- title:
--   Trace Dual: trace mem
-- statement:
--   The Trace Dual construction uses the trace mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceDualAtPlace.lean#L35-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/TraceDualAtPlace.lean#L35-L41

import Definitions.hex_45.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGoodOf
import Definitions.hex_d8.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TraceDualAtPlace
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Gunr GlobalTheory.CompanionTheory.Gunr.TraceDual
open NumberField IsDedekindDomain PositivityTheory.SiegelWeilFormula.Gunr HeckeCharacterZeroLocus.SiegelWeilU
open scoped TensorProduct
variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {d : ℕ}

theorem GlobalTheory.CompanionTheory.Gunr.TraceDual.trace_mem (O : Subring K) (b : Module.Basis (Fin d) K A)
    (hc : ∀ i j k, b.repr (b i * b j) k ∈ O) {x : A} (hx : ∀ k, b.repr x k ∈ O) :
    Algebra.trace K A x ∈ O := by sorry
