-- Prove2me | Theorems.hex_0b.hex_7b.Thm_GlobalTheory_CompanionTheory_TraceJac_integral_of_range
-- name    : GlobalTheory.CompanionTheory.TraceJac.integral_of_range
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:58:11.516447+00:00
-- url     : https://prove2.me/theorems/0b7b5d0d-2c5e-5ca8-a474-0c5fc5efa5f2
-- title:
--   Trace Jac: integral of range
-- statement:
--   The Trace Jac construction uses the integral of range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPderivNotDvd.lean#L105-L117
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsPderivNotDvd.lean#L105-L117

import Mathlib
import Definitions.hex_92.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FaithfulIntegralClosure
import Definitions.hex_2b.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsPderivNotDvd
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
open Polynomial

theorem GlobalTheory.CompanionTheory.TraceJac.integral_of_range {A R L : Type*} [CommRing A] [CommRing R] [Field L] [Algebra A L]
    [Algebra R L] (hr : ∀ a : A, algebraMap A L a ∈ (algebraMap R L).range) (x : L)
    (h : IsIntegral A x) : IsIntegral R x := by sorry
