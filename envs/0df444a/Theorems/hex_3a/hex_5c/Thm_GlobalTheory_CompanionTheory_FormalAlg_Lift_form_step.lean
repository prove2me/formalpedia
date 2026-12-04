-- Prove2me | Theorems.hex_3a.hex_5c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_form_step
-- name    : GlobalTheory.CompanionTheory.FormalAlg.Lift.form_step
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:53:16.117369+00:00
-- url     : https://prove2.me/theorems/3a5c2eb1-084e-5172-a077-8d7facb0a8e9
-- title:
--   Lift: form step
-- statement:
--   The Lift construction uses the form step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftClosedEmbedding.lean#L179-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FormalLiftClosedEmbedding.lean#L179-L249

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_9f.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningAffinePreimageStatement
import Definitions.hex_58.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechCoverCompatible
import Definitions.hex_a6.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningCechRestrictionCommutesStatement
import Definitions.hex_0f.hex_fc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningTwistedSectionTransition
import Definitions.hex_41.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftClosedEmbedding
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
variable (R : Type) [CommRing R] (I : Ideal R) (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))))
  (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left)
  (hβ : ∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e))
  (N : ∀ e, LB (Y e).left) (v : ∀ e, LB.Iso (N e) ((N (e + 1)).pull (β e)))
  (hN : ∀ e, (N e).IsLB ∧ (v e).IsGen) (d : ℤ) {ι : Type}
  (D : ∀ e, Finset ι → (Y e).left.Opens) (hDβ : ∀ e S, β e ⁻¹ᵁ D (e + 1) S = D e S)
  (S : Finset ι) (hDa : ∀ e, IsAffineOpen (D e S))
  (sh : ∀ e (_ : ι), SecOn (pw (N e) d) (D e S))
  (hshp : ∀ e j, red I Y N D β hβ v hN (fun e S => (hDβ e S).ge) d e S (SecOnR.of _ _ _ (sh (e + 1) j)) =
    SecOnR.of _ _ _ (sh e j))
  (hc : ∀ e, OperatorsCommute (ι := ι) (R := R) (A := fun t => Tm I Y N D d e t S)
    fun j t => mulT I Y N D d e t S (sh e j))
include hshp hDa

theorem GlobalTheory.CompanionTheory.FormalAlg.Lift.form_step (i : ι) (e : ℕ)
    (ih : ∀ (t : ℤ) (a : Tm I Y N D d e t S), ∃ (k n : ℕ) (Q : MvPolynomial ι R)
      (w : Tm I Y N D d e (n : ℤ) S), Q.IsHomogeneous n ∧ (k : ℤ) + t = n ∧
      w ∈ I • (⊤ : Submodule R (Tm I Y N D d e (n : ℤ) S)) ∧
      (MvPolynomial.X i : MvPolynomial ι R) ^ k • GrSum.of (hc e) t a =
        Q • GrSum.of (hc e) 0 (oneT I Y N D d e S) + GrSum.of (hc e) (n : ℤ) w)
    (t : ℤ) (a : Tm I Y N D d (e + 1) t S) :
    ∃ (k n : ℕ) (Q : MvPolynomial ι R) (w : Tm I Y N D d (e + 1) (n : ℤ) S),
      Q.IsHomogeneous n ∧ (k : ℤ) + t = n ∧
      w ∈ I • (⊤ : Submodule R (Tm I Y N D d (e + 1) (n : ℤ) S)) ∧
      (MvPolynomial.X i : MvPolynomial ι R) ^ k • GrSum.of (hc (e + 1)) t a =
        Q • GrSum.of (hc (e + 1)) 0 (oneT I Y N D d (e + 1) S) +
          GrSum.of (hc (e + 1)) (n : ℤ) w := by sorry
