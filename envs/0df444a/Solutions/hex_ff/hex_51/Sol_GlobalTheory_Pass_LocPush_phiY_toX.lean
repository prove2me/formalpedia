-- Prove2me | solution 1 for GlobalTheory.Pass.LocPush.phiY_toX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:47:54.114443+00:00
-- url     : https://prove2.me/submissions/f1ae2c5b-4172-46e6-a923-ae7fb341db3b

import Mathlib
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Definitions.hex_f6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PushoutsMemSpanLocalSelmerPushouts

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
theorem _root_.solution (φ : ↥Y →ₗ[D.nd.O i] KOG (D.nd.O i) k) (y : ↥Y)
    (h : toX i w hw r x hc Y hst y ∈ (latY i w hw r x hc Y hst hY).T) :
    phiY i w hw r x hc Y hst hY M hM φ ⟨_, h⟩ = Br.phi (D.nbr i w hw) k (φ y) := by
  have e : (eY i w hw r x hc Y hst).symm ⟨_, h⟩ = y :=
    (eY i w hw r x hc Y hst).symm_apply_eq.2 (Subtype.ext rfl)
  change Br.phi (D.nbr i w hw) k (φ ((eY i w hw r x hc Y hst).symm ⟨_, h⟩)) = _
  rw [e]
end GlobalTheory.Pass.LocPush
