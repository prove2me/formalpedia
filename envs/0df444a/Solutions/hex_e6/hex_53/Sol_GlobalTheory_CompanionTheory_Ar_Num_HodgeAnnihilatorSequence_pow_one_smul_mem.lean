-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.HodgeAnnihilatorSequence.pow_one_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T10:59:07.688215+00:00
-- url     : https://prove2.me/submissions/a0b2e110-2732-4dc2-9d92-47505dcbefa8

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_65.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeTestPointMembershipStatement
import Definitions.hex_f8.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeImageBaseChangeStatement
import Definitions.hex_a0.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeSecondGoodnessStatement
import Definitions.hex_35.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeAnnihilatorLatticeHoldsStatement
import Definitions.hex_b8.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeImageLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.HodgeAnnihilatorSequence
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
namespace GlobalTheory.CompanionTheory.Ar.Num.HodgeAnnihilatorSequence
theorem _root_.solution {E : Type} [AddCommGroup E] [Module Ω E] {R : Subalgebra o Ω} {N : ℕ}
    {L : AddSubgroup E} (hL : LocFree R N L) {p : ℕ} {w : Ω} (hw : ∃ c ∈ R, (p : Ω) = c * w) {v : E}
    (hv : w • v ∈ L) : ∃ m : ℕ, (p : Ω) ^ m • v ∈ L := by
  obtain ⟨c, hc, e⟩ := hw
  refine ⟨1, ?_⟩
  rw [pow_one, e, mul_smul]
  exact hL.1 c hc _ hv
end GlobalTheory.CompanionTheory.Ar.Num.HodgeAnnihilatorSequence
