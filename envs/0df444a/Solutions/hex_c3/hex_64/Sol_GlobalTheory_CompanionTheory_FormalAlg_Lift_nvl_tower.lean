-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FormalAlg.Lift.nvl_tower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:14:17.217862+00:00
-- url     : https://prove2.me/submissions/ff728121-027c-4b2d-99ac-f285323c0cff

import Mathlib
import Definitions.hex_2e.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubPairRight
import Definitions.hex_4f.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningRestrictionCompatibleOpens
import Definitions.hex_fb.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FormalLiftSectionsNonvanishing
import Theorems.hex_0d.hex_38.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_nvl_le
import Theorems.hex_74.hex_4c.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_nvl_redL
import Theorems.hex_1f.hex_b9.Thm_GlobalTheory_CompanionTheory_FormalAlg_Lift_preimage_beta_injective
import Theorems.hex_8e.hex_3f.Thm_GlobalTheory_AbLaw_isLB_pw
import Theorems.hex_ca.hex_1e.Thm_GlobalTheory_AffineThickening_Lifts_zero
import Theorems.hex_36.hex_e4.Thm_GlobalTheory_CompanionTheory_FormalAlg_pullPow_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
variable {R : Type} [CommRing R] (I : Ideal R)
  (Y : ∀ e : ℕ, Over (Spec (CommRingCat.of (R ⧸ I ^ (e + 1)))))
  (β : ∀ e, (Y e).left ⟶ (Y (e + 1)).left)
  (hβ : ∀ e, IsPullback (β e) (Y e).hom (Y (e + 1)).hom (thickTrans R I e))
  (N : ∀ e, LB (Y e).left) (v : ∀ e, LB.Iso (N e) ((N (e + 1)).pull (β e)))
  (hN : ∀ e, (N e).IsLB ∧ (v e).IsGen)
  {ι : Type} (D : ∀ e, Finset ι → (Y e).left.Opens)
namespace GlobalTheory.CompanionTheory.FormalAlg.Lift
theorem _root_.solution (hD : ∀ e S, β e ⁻¹ᵁ D (e + 1) S = D e S) (a : ℤ) (S : Finset ι)
    (x : ∀ e, SecOn (pw (N e) a) (D e S))
    (hx : ∀ e, red I Y N D β hβ v hN (fun e S => (hD e S).ge) a e S (SecOnR.of _ _ _ (x (e + 1))) =
      SecOnR.of _ _ _ (x e))
    (O : ∀ e, (Y e).left.Opens) (hO : ∀ e, β e ⁻¹ᵁ O (e + 1) = O e) (h0 : nvl (x 0) = O 0) (e : ℕ) :
    nvl (x e) = O e := by
  induction e with
  | zero => exact h0
  | succ e ih =>
    apply preimage_beta_injective I Y β hβ e
    rw [hO e, ← ih]
    have h1 := nvl_redL I Y β hβ (fun e => pw (N e) a) (fun e => pullPow (v e) a)
      (fun e => ⟨isLB_pw (hN e).1 a, pullPow_isGen (v e) a (hN e).2⟩) e (D (e + 1) S) (D e S)
      (hD e S).ge (x (e + 1))
    have h2 : β e ⁻¹ᵁ nvl (x (e + 1)) ≤ D e S := by
      rw [← hD e S]
      exact (β e).preimage_mono (nvl_le _)
    rw [inf_eq_right.2 h2] at h1
    rw [← h1]
    exact congrArg nvl (hx e).symm ▸ rfl
end GlobalTheory.CompanionTheory.FormalAlg.Lift
