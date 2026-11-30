-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology.wInter
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:30:19.830862+00:00
-- url     : https://prove2.me/submissions/c82baff8-abcc-4361-9432-c6704ff2f736

import Definitions.hex_43.hex_33.Def_Formalism_WachLatticeTwists_SandwichH1Classes_HypothesisWGivesUnitCongruence
import Definitions.hex_bd.hex_44.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_GmIApply
import Definitions.hex_04.hex_e6.Def_Formalism_WachLatticeTwists_SandwichH1Classes_SandwichH1Proofs_MatrixMapH1EqOnH1
import Theorems.hex_6e.hex_58.Thm_P2M_Formalism_RepresentationBoundsCohomology_CyclotomicTwistCohomology_map_inj___28b6ec041127
import Theorems.hex_f2.hex_bd.Thm_Formalism_RepresentationBoundsCohomology_TorsionBoundCyclotomic_h0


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
theorem _root_.solution : StatWInter := by
  intro ℓ _ R r L En M0 h0 W A F hA g
  have key : A.map (R.actA g) * (L.ρ g).map (algebraMap ℤ_[ℓ] R.AA)
      = ((R.cx g) ^ M0 • W.Gm g).map R.jA * A := by
    apply map_inj_ι R F
    have e1 : (A.map (R.actA g)).map R.ι = (A.map R.ι).map (R.act g) := by
      ext i j
      exact F.eqι g _
    have e2 : ((L.ρ g).map (algebraMap ℤ_[ℓ] R.AA)).map R.ι = (L.ρ g).map (algebraMap ℤ_[ℓ] R.WC) := by
      ext i j
      exact F.algι _
    have e3 : ((R.ι (R.jA R.x)) ^ M0 • W.Xx).map (R.act g)
        = (R.ι (R.jA (R.cx g)) * R.ι (R.jA R.x)) ^ M0 • W.Xx.map (R.act g) := by
      ext i j
      simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, map_mul, map_pow]
      rw [← F.eqι, F.gx, map_mul]
    have e4 : (((R.cx g) ^ M0 • W.Gm g).map R.jA).map R.ι
        = (R.ι (R.jA (R.cx g))) ^ M0 • ((W.Gm g).map R.jA).map R.ι := by
      ext i j
      simp
    rw [Matrix.map_mul, Matrix.map_mul, e1, e2, hA, e3, e4, Matrix.smul_mul, W.W2 g, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, mul_pow]
  have := congrArg (fun M => M.map R.ϑ) key
  simp only [Matrix.map_mul] at this
  have f1 : (A.map (R.actA g)).map R.ϑ = (A.map R.ϑ).map (R.actO g) := by
    ext i j
    exact F.eqϑ g _
  have f2 : ((L.ρ g).map (algebraMap ℤ_[ℓ] R.AA)).map R.ϑ = (L.sl R.actO).Mx g := by
    ext i j
    exact F.algϑ _
  rw [f1, f2] at this
  exact this
end Formalism.RepresentationBoundsCohomology.CyclotomicTwistCohomology
