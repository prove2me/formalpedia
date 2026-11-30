-- Prove2me | solution 1 for GlobalTheory.Oscillator.inner_pderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:00:59.768758+00:00
-- url     : https://prove2.me/submissions/ddc4b6e4-05ab-4d64-8b52-0370d7adfccb

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_91.hex_04.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ContinuousOfDense
import Definitions.hex_a4.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NotTrivialAndTwist
import Definitions.hex_d7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsGrpDataMapHaar
import Definitions.hex_fd.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoverTensorHom
import Definitions.hex_81.hex_33.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_OscActMonomialOfUnique
import Theorems.hex_3f.hex_58.Thm_GlobalTheory_Oscillator_inner_X_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open Formalism.BasicNotions.TH MvPolynomial GlobalTheory.FockAlg
open scoped Matrix
open GlobalTheory.Oscillator
variable {P Q : ℕ}
variable {σ H : Type} [DecidableEq σ] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {ι : MvPolynomial σ ℂ →ₗ[ℂ] H}
namespace GlobalTheory.Oscillator
theorem _root_.solution (h : IsFockIP ι) (l : σ) (f g : MvPolynomial σ ℂ) :
    inner ℂ (ι (pderiv l f)) (ι g) = inner ℂ (ι f) (ι (X l * g)) := by
  rw [← inner_conj_symm, ← inner_X_mul h, inner_conj_symm]
end GlobalTheory.Oscillator
