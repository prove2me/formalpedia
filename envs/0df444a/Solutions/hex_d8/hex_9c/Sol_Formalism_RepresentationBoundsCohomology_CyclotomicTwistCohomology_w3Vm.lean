-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.w3Vm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:57:49.383015+00:00
-- url     : https://prove2.me/submissions/ba128f24-7b9a-4521-bfc5-1ff364e9084f

import Definitions.hex_43.hex_33.Def_Formalism_WachLatticeTwists_SandwichH1Classes_HypothesisWGivesUnitCongruence
import Definitions.hex_bd.hex_44.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_GmIApply
import Definitions.hex_04.hex_e6.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_MatrixMapH1EqOnH1
import Theorems.hex_6f.hex_33.Thm_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_gmIter
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0
import Theorems.hex_bb.hex_f8.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_w3Um


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
open Matrix Formalism.RepresentationBoundsCohomology.TorsionBoundCyclotomic Polynomial
namespace Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
theorem _root_.solution : HypothesisWGivesUnitCongruence := by
  intro ℓ _ R r L En M0 h0 W F a b
  have hℓ : ℓ.Prime := Fact.out
  have hz : R.z ∣ (ℓ : R.Tt.Om) := ⟨R.z', by rw [F.zz]; simp⟩
  have hϖ : R.ϖ ∣ (ℓ : R.Tt.Om) := ⟨R.ϖ₁, by rw [F.ϖϖ]; simp⟩
  have := w3Um ℓ hℓ R.As R.Tt.Om R.σ R.πs R.ϑs R.z R.ϖ R.ϖ' r R.s (n0 ℓ (M0 + h0)) (W.Gm R.γ)
    F.σ1 F.σ2 (W.W3 R.γ) F.ϑπ F.dv' hz hϖ F.dvd a b
  rw [← gmIter ℓ R r L En M0 h0 W F, ← F.pg] at this
  have e : (VmW R L W - 1) a b
      = R.ϑs (W.Gm (R.p R.gg) a b - (1 : Matrix (Fin r) (Fin r) R.As) a b) := by
    rw [map_sub, Matrix.sub_apply]
    congr 1
    by_cases h : a = b <;> simp [Matrix.one_apply, h]
  rw [e]
  exact this
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
