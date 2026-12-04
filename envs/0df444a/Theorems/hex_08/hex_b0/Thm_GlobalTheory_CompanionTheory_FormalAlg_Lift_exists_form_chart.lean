-- Prove2me | Theorems.hex_08.hex_b0.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_exists_form_chart
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_form_chart
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:50:12.38819+00:00
-- url     : https://prove2.me/theorems/08b0c605-1002-5731-8ef4-83ded394007f
-- title:
--   Lift: exists form chart
-- statement:
--   The Lift construction uses the exists form chart property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftClosedEmbedding.lean#L114-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftClosedEmbedding.lean#L114-L158

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_9f.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningAffinePreimageStatement
import Definitions.hex_58.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechCoverCompatible
import Definitions.hex_a6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechRestrictionCommutesStatement
import Definitions.hex_0f.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningTwistedSectionTransition
import Definitions.hex_41.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftClosedEmbedding
import Theorems.hex_e3.hex_ff.Thm_GlobalTheory_AffineThickening_Lifts_mul_zero
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.AbLaw PositivityTheory.FormalThickening
open GlobalTheory.ProjSpace GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FormalAlg GlobalTheory.CompanionTheory.FormalAlg.Lift
variable {X : Scheme.{0}} {R : Type} [CommRing R] (f : X ⟶ Spec (CommRingCat.of R)) {N : LB X}
  (d : ℤ) {V : X.Opens} {ι : Type}

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.exists_form_chart (hN : N.IsLB) (σ : ι → SecOn (pw N d) V)
    (hx : OperatorsCommute (ι := ι) (R := R) (A := fun t => SecOnR f (pw N (d * t)) V)
      fun j t => mulRight f (by ring) (σ j)) (i : ι)
    (hb : ∀ t : ℤ, Function.Surjective
      (mulRight (a := d * t) (c := d * (t + 1)) f (by ring) (σ i)))
    (r : ι → Γ(X, V))
    (hr : ∀ j (k : (pw N d).ι), GlobalTheory.LB.coord (σ j) k =
      rs X (inf_le_left : V ⊓ (pw N d).U k ≤ V) (r j) * GlobalTheory.LB.coord (σ i) k)
    (hs : Function.Surjective (MvPolynomial.eval₂Hom (cst f V) r)) (t : ℤ)
    (a : SecOnR f (pw N (d * t)) V) :
    ∃ (k n : ℕ) (Q : MvPolynomial ι R), Q.IsHomogeneous n ∧ (k : ℤ) + t = n ∧
      (MvPolynomial.X i : MvPolynomial ι R) ^ k • GrSum.of hx t a =
        Q • GrSum.of hx 0 (SecOnR.of f _ V (oneOn N (mul_zero d) V)) := by sorry
