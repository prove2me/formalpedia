-- Prove2me | solution 1 for Formalism.MainNotions.N.KLift.liftCol_evE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:53:31.28745+00:00
-- url     : https://prove2.me/submissions/a8789301-0d5c-441b-b46a-bc64da27fa15

import Definitions.hex_8a.hex_7d.Def_Formalism_AdmissibleDesigns_FiniteClassesContinuousLattice
import Definitions.hex_fe.hex_93.Def_Formalism_AdmissibleDesigns_SelfGood
import Definitions.hex_ed.hex_0e.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_LiftingConditionOfWindows
import Definitions.hex_ea.hex_bc.Def_Formalism_AdmissibleDesigns_RankReductionIdempotentOne
import Definitions.hex_12.hex_2e.Def_Formalism_AdmissibleDesigns_FiniteClassesLocalEq
import Theorems.hex_f0.hex_78.Thm_Formalism_MainNotions_N_KLift_mkK_inj
import Theorems.hex_c2.hex_8e.Thm_Formalism_MainNotions_N_KLift_mkK_span
import Theorems.hex_18.hex_1d.Thm_Formalism_MainNotions_N_KLift_lift_integral_column
import Theorems.hex_bd.hex_b8.Thm_Formalism_MainNotions_N_KHf_liftK_equiv
import Theorems.hex_5d.hex_e5.Thm_Formalism_MainNotions_N_KHf_liftK_mkK
import Theorems.hex_81.hex_28.Thm_Formalism_MainNotions_N_KHf_locRep_mkK


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
variable [hT2Core : Fact ReciprocityTheory.ChartRestriction.T2.Core]
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.KLift
open Formalism.MainNotions.N.KHf Formalism.WeaklyAdmissibleFiltrations Formalism.NG Module
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N NumberField IsDedekindDomain
variable {D : D7} (i : D.nd.Loc) (dc : TruncatedSeriesCountingIdentities.Decl D i)
variable (r : D.nd.X i → (GE D.nd →* GL (Fin D.R.nV) (D.nd.O i)))
  {X' : Type} {d : Type} [Fintype d] [DecidableEq d]
  {R' : Subalgebra (D.nd.O i) (X' → Matrix d d (FractionRing (D.nd.O i)))} {Tc : Type} [CommRing Tc] [Algebra Tc R']
  (r' : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* R') (χ : (D.nd.Om ≃ₐ[D.host.E] D.nd.Om) →* Tcˣ)
namespace Formalism.MainNotions.N.KLift
theorem _root_.solution (eR : HeightOneSpectrum (𝓞 D.host.E) → ℕ) (hA : TruncatedSeriesCountingIdentities.LiftExponentAtPlaces i r dc eR) (hG : K.SelfGood i)
    (δO : D.nd.O i) [Module.Finite (D.nd.O i) ↥(Ideal.span {δO})] [Module.Free (D.nd.O i) ↥(Ideal.span {δO})]
    {PE : Type} [AddCommGroup PE] [Module R' PE] [Module (D.nd.O i) PE] [SMulCommClass R' (D.nd.O i) PE]
    [Module.Finite (D.nd.O i) PE] [Module.Free (D.nd.O i) PE]
    (evE : PE →ₗ[D.nd.O i] ↥(Ideal.span {δO})) (hevE : ∀ g a, evE (uElt r' χ g • a) = evE a)
    (hevs : Function.Surjective evE)
    (hemb : ∀ l, EmbAt i dc r (hnCol i dc l)
      (locRep (resRep (uRep (D.nd.O i) (M := PE) r' χ) (Γn i dc (K.colIdx i dc l)))))
    (hMs : ∀ l, MsCont i dc r (hnCol i dc l)) :
    LiftCol i dc (Hfe₁ i dc r' χ) (HfE₂ i dc δO)
      (fun l => Formalism.RepresentationBoundsCohomology.JL.mapH1 _ _ evE (Formalism.RepresentationBoundsCohomology.JL.ev_equiv_triv r' χ (Γn i dc (K.colIdx i dc l)) evE hevE))
      (fun n => eR (K.plOf i dc n)) := by
  intro l
  have hev := Formalism.RepresentationBoundsCohomology.JL.ev_equiv_triv r' χ (Γn i dc (K.colIdx i dc l)) evE hevE
  have hQ : ∀ (γ : ↥(Γn i dc (K.colIdx i dc l))) (m : ↥(Ideal.span {δO})),
      mkK (O := D.nd.O i) (Representation.trivial (D.nd.O i) ↥(Γn i dc (K.colIdx i dc l)) ↥(Ideal.span {δO}) γ m) =
        locRep (Representation.trivial (D.nd.O i) ↥(Γn i dc (K.colIdx i dc l)) ↥(Ideal.span {δO})) γ (mkK m) :=
    fun γ m => (locRep_mkK _ γ m).symm
  exact lift_integral_column i dc r eR hA hG (hnCol i dc l) (hcCol i dc l)
    (ρVP := locRep (resRep (uRep (D.nd.O i) (M := PE) r' χ) (Γn i dc (K.colIdx i dc l))))
    (ρVQ := locRep (Representation.trivial (D.nd.O i) ↥(Γn i dc (K.colIdx i dc l)) ↥(Ideal.span {δO})))
    (jP := mkK) (jQ := mkK) mkK_inj mkK_inj (fun γ m => (locRep_mkK _ γ m).symm) hQ mkK_span mkK_span
    (f0 := liftK (mkK ∘ₗ evE))
    (liftK_equiv _ _ (mkK ∘ₗ evE) (fun γ m => by rw [LinearMap.comp_apply, LinearMap.comp_apply, hev, hQ]))
    (fun m => liftK_mkK _ m) hev hevs (hemb l) (hMs l)
end Formalism.MainNotions.N.KLift
