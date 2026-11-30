-- Prove2me | solution 1 for GlobalTheory.Pass.LocPush.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:54:32.3604+00:00
-- url     : https://prove2.me/submissions/cdcb729d-0e08-468b-a2b0-deb19746743c

import Mathlib
import Definitions.hex_89.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocMulVec
import Definitions.hex_c5.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitOfClosure
import Definitions.hex_f7.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PotentiallyCrystallineModuleEqCrystallineRestric
import Definitions.hex_f6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PushoutsMemSpanLocalSelmerPushouts
import Theorems.hex_ff.hex_51.Thm_GlobalTheory_Pass_LocPush_phiY_toX
import Theorems.hex_e5.hex_8f.Thm_GlobalTheory_Pass_LocPush_phiY_gmap
import Theorems.hex_62.hex_08.Thm_GlobalTheory_Pass_LocPush_pushoutCocycle_mem_blochKatoSelmer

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
namespace GlobalTheory.Pass.LocPush
theorem _root_.solution : ∀ (D : D7), FontaineAtPlacesOverL (D := D) → ∀ (i : D.nd.Loc) (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i))), GoodR D.nd i r → ∀ (Xs : Set (D.nd.X i)) (w : HeightOneSpectrum (𝓞 D.host.E)) (hw : w ∈ placesOver D.host.E (D.nd.l i)) (n : ℕ), PotFam i w hw (fun x : ↥Xs => rTwO D.nd i r x) n → ∀ {k : ℕ} (M : GE D.nd →* Matrix (Fin k) (Fin k) (D.nd.O i)) (hM : Continuous fun g => M g) (a : ℕ) (x : Fin a → D.nd.X i), (∀ j, x j ∈ Xs) → ∀ (hc : ∀ j, Continuous fun g => Br.loc D.nbr i w hw (rTwO D.nd i r (x j)) g) (E : Fin a → Fin D.R.nV → KK D.nd i) (Y : Submodule (D.nd.O i) (Fin a → Fin D.R.nV → KK D.nd i)), Y.FG → ∀ (hst : (∀ γ : GE D.nd, ∀ y ∈ Y, (fun j => (mapM (toK D.nd i) (rTwO D.nd i r (x j)) γ).mulVec (y j)) ∈ Y)) (hE : (∀ γ : GE D.nd, (fun j => (mapM (toK D.nd i) (rTwO D.nd i r (x j)) γ).mulVec (E j) - E j) ∈ Y)), ∀ c ∈ GlobalTheory.Pass.LocDirect.pushSet i w hw r M x E Y hst hE, c ∈ BlochKatoDuality.spanPush (Br.PD D.loc D.nbr i w hw) (GlobalTheory.Pass.LocDirect.Xgrep i w hw r x hc Y hst) (GlobalTheory.Pass.LocDirect.ModuleGaloisRepresentation i w hw M hM) (Br.locLat D.nbr i w hw M) := by
  intro D hAdm i r _ Xs w hw n hpf k M hM a x hx hc E Y hY hst hE c hcm
  obtain ⟨K', h, hN, hF, hS, Sig, Fr, -, -, -, -, hall⟩ := hpf
  obtain ⟨φ, hφ, rfl⟩ := hcm
  have hz := pushoutCocycle_mem_blochKatoSelmer i w hw r x hc Y hst E hE hAdm K' h hN hF hS (fun j => (hall ⟨x j, hx j⟩).1)
  have hT : cocY i w hw r x hc Y hst E hE ∈ latticeCocycles (latY i w hw r x hc Y hst hY) :=
    ⟨hz.1, fun g _ => ⟨_, rfl⟩⟩
  apply Submodule.subset_span
  refine ⟨latY i w hw r x hc Y hst hY, phiY i w hw r x hc Y hst hY M hM φ,
    phiY_gmap i w hw r x hc Y hst hY M hM φ hφ, ⟨_, hT⟩, ⟨hT, hz⟩, ?_⟩
  funext g
  exact (phiY_toX i w hw r x hc Y hst hY M hM φ _ _).symm
end GlobalTheory.Pass.LocPush
