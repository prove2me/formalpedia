-- Prove2me | solution 1 for GlobalTheory.BKGal.JumpConst.exists_uhat_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T11:20:34.750114+00:00
-- url     : https://prove2.me/submissions/5ed7aa71-67a4-4898-b5eb-03822097535d

import Mathlib
import Definitions.hex_33.hex_13.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZAEqAlgebraMapPt
import Definitions.hex_95.hex_f1.Def_Development_AbelianVarietyTheory_CrystallinePeriods_RingBasics
import Definitions.hex_16.hex_48.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CoeffDeRhamPlusActionConstantsGaloisComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BK GlobalTheory.BKReal GlobalTheory.BKGal GlobalTheory.Per Matrix
open scoped Formalism.Per
noncomputable section
open GlobalTheory GlobalTheory.BKGal GlobalTheory.BKGal.JumpConst
variable {l : ℕ} [hl : Fact l.Prime]
variable (O : Type) [CommRing O] [Algebra ℤ_[l] O]
variable {O}
variable {O : Type} [CommRing O] [Algebra ℤ_[l] O] [Module.Free ℤ_[l] O] [Module.Finite ℤ_[l] O]
  {e : ℕ} [NeZero e] (K : Type) [NormedField K] [IsUltrametricDist K] [Algebra O K] [IsUnitBall O K]
  [NormedAlgebra ℚ_[l] K] [CompleteSpace K] (ϖ : PiSys l e)
variable (O)
namespace GlobalTheory.BKGal.JumpConst
theorem _root_.solution : ∃ w : Ahat O K l e, uhat O K l e = piHat O K + Ehat O K l e * w := by
  obtain ⟨v, hv⟩ := AhatEq.associated_taylor (AhatEq.separable_E K l e)
  refine ⟨AhatEq.equivAhat O K l e v, ?_⟩
  have h1 : AhatEq.equivAhat O K l e (AhatEq.taylor (Polynomial.X ^ e + Polynomial.C (l : K)) Polynomial.X) =
      uhat O K l e := by
    have := AhatEq.toAhat_taylor O K l e Polynomial.X
    rw [AhatEq.incl, Polynomial.aeval_X] at this
    exact this
  have h2 : AhatEq.equivAhat O K l e (AhatEq.taylor (Polynomial.X ^ e + Polynomial.C (l : K))
      (Polynomial.X ^ e + Polynomial.C (l : K))) = Ehat O K l e := by
    have := AhatEq.toAhat_taylor O K l e (Polynomial.X ^ e + Polynomial.C (l : K))
    exact this.trans (congrArg (ofAl O K l e) (AhatEq.incl_E O K l e))
  rw [← h1, ← h2, ← map_mul, hv, piHat, ← map_add]
  congr 1
  rw [AhatEq.taylor, Polynomial.aeval_X]
end GlobalTheory.BKGal.JumpConst
