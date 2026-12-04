-- Prove2me | solution 1 for GlobalTheory.CobEdges.sumElim_zero_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:57:55.038291+00:00
-- url     : https://prove2.me/submissions/705f5e9c-d0d6-48bd-9ff5-0bc24b03b422

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {R : Type} [CommRing R] {d : ℕ} {τ : Type}
namespace GlobalTheory.CobEdges
theorem _root_.solution (a : Fin d →₀ ℕ) :
    Finsupp.sumElim (0 : Fin d →₀ ℕ) a =
      Finsupp.embDomain (Function.Embedding.inr : Fin d ↪ Fin d ⊕ Fin d) a := by
  ext s
  cases s with
  | inl i =>
    rw [Finsupp.sumElim_apply, Sum.elim_inl, Finsupp.embDomain_of_notMem_range]
    · rfl
    · rintro ⟨j, hj⟩
      exact Sum.inr_ne_inl hj
  | inr i =>
    rw [Finsupp.sumElim_apply, Sum.elim_inr]
    exact (Finsupp.embDomain_apply_self (Function.Embedding.inr : Fin d ↪ Fin d ⊕ Fin d) a i).symm
end GlobalTheory.CobEdges
