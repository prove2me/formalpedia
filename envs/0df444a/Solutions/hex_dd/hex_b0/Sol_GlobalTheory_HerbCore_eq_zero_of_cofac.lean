-- Prove2me | solution 1 for GlobalTheory.HerbCore.eq_zero_of_cofac
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T11:01:21.562618+00:00
-- url     : https://prove2.me/submissions/615d0222-4c07-4fda-ac21-c65c2709174e

import Mathlib
import Definitions.hex_7d.hex_fa.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_MultiplicationKernelIdentity
import Definitions.hex_74.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PreEig
import Definitions.hex_3c.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsSaturatedSubmoduleIffExistsIsComplOfValuationR
import Definitions.hex_aa.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelLengthFiltrationInterKerCofactorLinearFactor
import Theorems.hex_25.hex_ce.Thm_GlobalTheory_HerbCore_ev_cofac_self_ne_zero
import Theorems.hex_45.hex_14.Thm_GlobalTheory_HerbCore_eq_zero_of_ev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.MultiplicationKernelIdentity GlobalTheory.HermitianPreEigenvalues Polynomial Module
noncomputable section
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HerbCore
variable {C : Type} [Field C] {v : AddValuation C (WithTop ℝ)} {S : Type} [Fintype S] [DecidableEq S]
  {a : S → Int0 v} {N : ℕ} {Fil : Submodule (RS a) (Fin N → RS a)}
namespace GlobalTheory.HerbCore
theorem _root_.solution (ha : Function.Injective a) (τ : S) (r : RS a) (hP : cofac a τ * r = 0)
    (h : ∀ s, s ≠ τ → ev a s r = 0) : r = 0 := by
  refine eq_zero_of_ev ha r fun s => ?_
  by_cases hs : s = τ
  · subst hs
    have := congrArg (ev a s) hP
    rw [map_mul, map_zero] at this
    exact (mul_eq_zero.mp this).resolve_left (ev_cofac_self_ne_zero ha s)
  · exact h s hs
end GlobalTheory.HerbCore
