-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.HaSteps.SlopeTestRemainingChoices.powSpan_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T10:41:06.893164+00:00
-- url     : https://prove2.me/submissions/c4600646-512a-4167-a5b5-da3c86fdccd5

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_ca.hex_6b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeTestPointMembership
import Definitions.hex_47.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemOfTestIdeal
import Definitions.hex_df.hex_48.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_PowSpanLocFreeBaseChange
import Definitions.hex_3f.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChange
import Definitions.hex_df.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_KernelGraphBaseChangeHolds
import Definitions.hex_a4.hex_51.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeSecondGoodness
import Definitions.hex_4b.hex_cd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeAnnihilatorLatticeHolds
import Definitions.hex_5e.hex_70.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_HodgeDivisorIdealLattice

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Num
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.HaSteps GlobalTheory.CompanionTheory.Ar.Num.HaSteps.SlopeTestRemainingChoices
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ}
  {D : LieLatticeData Ω F n Sg r s} {R : Subalgebra o Ω} {p : ℕ} {w : Ω} {χ : Sg → F → Ω}
namespace GlobalTheory.CompanionTheory.Ar.Num.HaSteps.SlopeTestRemainingChoices
theorem _root_.solution (R : Subalgebra o Ω) (p : ℕ) (X : AddSubgroup Ω) (hX : ∀ c ∈ X, c ∈ R) :
    ∀ c ∈ powSpan R p X, c ∈ R := by
  have : powSpan R p X ≤ R.toSubring.toAddSubgroup := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨a, ha, _, ⟨x, hx, rfl⟩, rfl⟩
    exact R.mul_mem ha (R.pow_mem (hX x hx) p)
  exact fun c hc => this hc
end GlobalTheory.CompanionTheory.Ar.Num.HaSteps.SlopeTestRemainingChoices
