-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.FundGen.mIdeal_ne_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:13:50.410597+00:00
-- url     : https://prove2.me/submissions/7d1d1b2b-54b4-4bc2-8348-ed642caf106a

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.GR.FundGen
namespace GlobalTheory.CompanionTheory.Ar.GR.FundGen
theorem _root_.solution {C : Type} [Field C] (v : Valuation C NNReal) (R : Type) [CommRing R]
    [Algebra R C] (hv : v.Integers R) : mIdeal v R hv ≠ ⊤ := by
  intro h
  have h1 : (1 : R) ∈ mIdeal v R hv := by rw [h]; exact Submodule.mem_top
  rw [mem_mIdeal, map_one, map_one] at h1
  exact lt_irrefl _ h1
end GlobalTheory.CompanionTheory.Ar.GR.FundGen
