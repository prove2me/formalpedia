-- Prove2me | solution 1 for GlobalTheory.Pass.LocPush.phiY_gmap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:29:15.465218+00:00
-- url     : https://prove2.me/submissions/66b2dd08-cc01-42fd-a623-6d613e2e31b4

import Mathlib
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Definitions.hex_f6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PushoutsMemSpanLocalSelmerPushouts
import Theorems.hex_5d.hex_be.Thm_GlobalTheory_Pass_LocPush_phi_WKG
import Theorems.hex_ff.hex_51.Thm_GlobalTheory_Pass_LocPush_phiY_toX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass Formalism.MainNotions.PairedCharacterCondition
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
noncomputable section
open GlobalTheory GlobalTheory.Pass GlobalTheory.Pass.LocPush
open GlobalTheory.Pass.LocDirect
variable {D : D7} (i : D.nd.Loc) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i))
  (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
variable {a : ℕ} (x : Fin a → D.nd.X i)
  (hc : ∀ j, Continuous fun g => Br.loc D.nbr i w hw (rTwO D.nd i r (x j)) g)
  (Y : Submodule (D.nd.O i) (Fin a → Fin D.R.nV → KK D.nd i))
  (hst : ∀ γ : GE D.nd, ∀ y ∈ Y,
    (fun j => (mapM (toK D.nd i) (rTwO D.nd i r (x j)) γ).mulVec (y j)) ∈ Y)
  (hY : Y.FG) {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (hM : Continuous fun g => M g)
namespace GlobalTheory.Pass.LocPush
theorem _root_.solution (φ : ↥Y →ₗ[D.nd.O i] KOG (D.nd.O i) k)
    (hφ : ∀ (γ : GE D.nd) (y : ↥Y), φ ⟨_, hst γ y.1 y.2⟩ = WKG M γ (φ y)) :
    BlochKatoDuality.IsGMapD (latY i w hw r x hc Y hst hY) (Br.locLat D.nbr i w hw M) (phiY i w hw r x hc Y hst hY M hM φ) := by
  intro g v
  obtain ⟨v, y, rfl⟩ := v
  have e1 : actT (latY i w hw r x hc Y hst hY) g ⟨_, ⟨y, rfl⟩⟩ =
      ⟨toX i w hw r x hc Y hst ⟨_, hst ((Br.iota D.nbr i w hw g : Gw D.nd w) : GE D.nd) y.1 y.2⟩, ⟨_, rfl⟩⟩ :=
    Subtype.ext (rho_toX i w hw r x hc Y hst g y)
  refine (congrArg (phiY i w hw r x hc Y hst hY M hM φ) e1).trans ?_
  refine (phiY_toX i w hw r x hc Y hst hY M hM φ _ _).trans ?_
  refine Eq.trans ?_ (congrArg (repD (Br.locLat D.nbr i w hw M) g) (phiY_toX i w hw r x hc Y hst hY M hM φ y ⟨y, rfl⟩).symm)
  rw [hφ]
  exact phi_WKG i w hw M g (φ y)
end GlobalTheory.Pass.LocPush
