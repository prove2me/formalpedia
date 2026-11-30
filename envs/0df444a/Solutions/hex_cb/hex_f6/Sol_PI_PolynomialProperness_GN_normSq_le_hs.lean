-- Prove2me | solution 1 for PI.PolynomialProperness.GN.normSq_le_hs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T04:42:31.442606+00:00
-- url     : https://prove2.me/submissions/91240995-da5f-48be-a672-803c08ab8254

import Definitions.hex_2b.hex_65.Def_Formalism_HermitianCurvature_FiniteOrderIntersectionInSmooth
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_b5.hex_15.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PolynomialProperness_ZhatNormLinearBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped ComplexConjugate
noncomputable section
open PI PI.PolynomialProperness PI.PolynomialProperness.GN
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace PI.PolynomialProperness.GN
theorem _root_.solution {ι : Type*} [Fintype ι] (M : Matrix ι ι ℂ) (i j : ι) :
    Complex.normSq (M i j) ≤ hs M := by
  unfold hs
  calc Complex.normSq (M i j) ≤ ∑ j', Complex.normSq (M i j') :=
        Finset.single_le_sum (f := fun j' => Complex.normSq (M i j'))
          (fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ j)
    _ ≤ ∑ i', ∑ j', Complex.normSq (M i' j') :=
        Finset.single_le_sum (f := fun i' => ∑ j', Complex.normSq (M i' j'))
          (fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _) (Finset.mem_univ i)
end PI.PolynomialProperness.GN
