-- Prove2me | solution 1 for GlobalTheory.CycClosure.clC_props
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T04:05:25.450743+00:00
-- url     : https://prove2.me/submissions/2c9a0b12-9807-4461-be1c-302d3ef3ce5b

import Mathlib
import Definitions.hex_2d.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ConcreteTwistFrameExtraExcludedOverSmallPrimes
import Definitions.hex_f8.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntegersCompletion
import Definitions.hex_f8.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ClosureAdjoinUnitBallCoeffBoundStatement
import Definitions.hex_73.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCyclotomicUnramifiedCompletedIntegers
import Theorems.hex_d5.hex_21.Thm_GlobalTheory_CycClosure_coe_clC
import Theorems.hex_30.hex_22.Thm_GlobalTheory_BigInt_exists_integers_completion


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.L2.NT Formalism.L2.TwC GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CycClosure
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.CycClosure
theorem _root_.solution (LL : Loc.FinExt l) (F : IntermediateField ℚ_[l] (PadicAlgCl l))
    (hF : LL.1 ⊔ Loc.MaximalUnramifiedExtension l = F) :
    ∃ _ : IsDiscreteValuationRing ↥(clC l F),
      IsAlgClosed (IsLocalRing.ResidueField ↥(clC l F)) ∧
      IsAdicComplete (IsLocalRing.maximalIdeal ↥(clC l F)) ↥(clC l F) ∧
      IsAdic (IsLocalRing.maximalIdeal ↥(clC l F)) ∧
      (∀ x ∈ clC l F, ∀ y ∈ clC l F, ‖x‖ ≤ ‖y‖ → x / y ∈ clC l F) := by
  subst hF
  obtain ⟨O, hdvr, -, -, hdiv, hres, hcomp, hadic, hO⟩ := GlobalTheory.BigInt.exists_integers_completion l LL
  have e : O = clC l (LL.1 ⊔ Loc.MaximalUnramifiedExtension l) := SetLike.coe_injective (hO.trans (coe_clC _).symm)
  subst e
  exact ⟨hdvr, hres, hcomp, hadic, hdiv⟩
end GlobalTheory.CycClosure
