-- Prove2me | Theorems.hex_37.hex_c8.Thm_GlobalTheory_CompanionTheory_TraceJac_trace_jac_dvr
-- name    : GlobalTheory.CompanionTheory.TraceJac.trace_jac_dvr
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:39:30.300396+00:00
-- url     : https://prove2.me/theorems/37c88aa4-39a7-4866-b509-49a376c6a3c1
-- title:
--   Trace Jac: trace jac dvr
-- statement:
--   The Trace Jac construction uses the trace jac dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FaithfulIntegralClosure.lean#L263-L379
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FaithfulIntegralClosure.lean#L263-L379

import Mathlib
import Definitions.hex_be.hex_40.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsGoodPoly
import Definitions.hex_92.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FaithfulIntegralClosure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TraceJac
variable {R F L : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Field F] [Field L]
  [Algebra R F] [IsFractionRing R F] [Algebra F L] [Algebra R L] [IsScalarTower R F L]
  [FiniteDimensional F L] [Algebra.IsSeparable F L]
open IsDedekindDomain
include F

theorem GlobalTheory.CompanionTheory.TraceJac.trace_jac_dvr {n : Type*} [Fintype n] [DecidableEq n]
    (hnat : ∀ m : ℕ, m ≠ 0 → IsUnit (m : R))
    (E : n → Derivation ℤ L L)
    (hR : ∀ k (r : R), ∃ r' : R, E k (algebraMap R L r) = algebraMap R L r')
    (π : R) (hπ : Irreducible π) (j : n) (u : Rˣ) (hj : E j (algebraMap R L π) = algebraMap R L u)
    (c : L) (hc : IsIntegral R c) (b : n → L) (hb : ∀ l, IsIntegral R (b l)) :
    ∃ r : R, algebraMap R F r = Algebra.trace F L (c * (Matrix.of fun k l => E k (b l)).det) := by sorry
