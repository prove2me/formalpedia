-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_FibreReduction_span_int_induction_198808cafce4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:23:23.990273+00:00
-- url     : https://prove2.me/submissions/4e3b3048-9332-4e03-a606-6a9492e401ac

import Mathlib
import Definitions.hex_50.hex_50.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsReductionComplex
import Definitions.hex_b9.hex_a5.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PReductionComplex
import Theorems.hex_71.hex_ef.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_add_c719c188ed8b
import Theorems.hex_ee.hex_f8.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GenOnFibres_IsRep_zero_bab5d903878b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
open GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
theorem _root_.solution {A : Type*} [AddCommGroup A] (h : Module ℤ A) {s : Set A} {P : A → Prop}
    (mem : ∀ x ∈ s, P x) (zero : P 0) (add : ∀ x x', P x → P x' → P (x + x')) (neg : ∀ x, P x → P (-x))
    {x : A} (hx : x ∈ @Submodule.span ℤ A _ _ h s) : P x := by
  obtain rfl : h = AddCommGroup.toIntModule A := Subsingleton.elim _ _
  induction hx using Submodule.span_induction with
  | mem x hx => exact mem x hx
  | zero => exact zero
  | add x x' _ _ hx hx' => exact add x x' hx hx'
  | smul r x _ hx =>
    induction r using Int.induction_on with
    | zero => rw [zero_smul]; exact zero
    | succ n ih => rw [add_smul, one_smul]; exact add _ _ ih hx
    | pred n ih => rw [sub_smul, one_smul, sub_eq_add_neg]; exact add _ _ ih (neg _ hx)
end GroundTheory.Heights₂.Heights.HilbertSamuel.FibreReduction
