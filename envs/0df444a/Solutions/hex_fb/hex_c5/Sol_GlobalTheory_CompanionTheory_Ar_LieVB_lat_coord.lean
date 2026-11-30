-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieVB.lat_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:16:29.914129+00:00
-- url     : https://prove2.me/submissions/bc42374e-3200-4083-b88a-40f4a7d2fed0

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
import Theorems.hex_ac.hex_20.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_co_exists
import Theorems.hex_9e.hex_81.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_co_inj
import Theorems.hex_ae.hex_f7.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_co_unique
import Theorems.hex_cd.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_co_onto
import Theorems.hex_9d.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_co_mul
import Theorems.hex_c8.hex_b8.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_co_smul
import Theorems.hex_33.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_tan_iff
import Theorems.hex_7e.hex_b1.Thm_GlobalTheory_CompanionTheory_Ar_LatDual_mem_span_basis_iff
import Theorems.hex_da.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_LieCarrier_genMap_fromSpecStalk
import Theorems.hex_da.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_LieEx_isTanAt_iff
import Theorems.hex_2e.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_lieLat_carrier


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieVB
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {X : Scheme.{0}} {G : Over X} [GrpObj G] [IsCommMonObj G] {Ω : Type} [Field Ω]
  {ξ : Spec (CommRingCat.of Ω) ⟶ X} {E : Type} [AddCommGroup E] [Module Ω E]
  {A B : Type} [CommRing A] [CommRing B] [Algebra A B]
  {J : Spec (CommRingCat.of B) ⟶ G.left} [IsOpenImmersion J]
  {J₀ : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion J₀]
  {g : ℕ} {d : Fin g → Derivation A B B} {w : Fin g → B →₀ B} {ε : B →+* Ω}
namespace GlobalTheory.CompanionTheory.Ar.LieVB
theorem _root_.solution (hc : IsChart J J₀) (hd : IsCoord d w) (hε : IsUnitIn J ξ ε) (M : LieModel G ξ E) :
    ∃ Bs : Module.Basis (Fin g) Ω E, ∀ (q : Cpt ξ) (εq : B →+* X.presheaf.stalk q.1),
      IsUnitIn J (T := X.presheaf.stalk q.1) (X.fromSpecStalk q.1) εq → ε = (genMap ξ q).comp εq →
      M.lat q = Submodule.span (regAt ξ q) (Set.range Bs) := by
  have tz : ∀ e, LieEx.zsec ξ ≫ (M.pt e : LieEx.ob ξ Ω ⟶ G) = 1 :=
    fun e => (LieEx.isTanAt_iff ξ G _).1 (M.tan e)
  have hex : ∀ e, ∃ y : Fin g → Ω, Co A J ε w (M.pt e : LieEx.ob ξ Ω ⟶ G) y :=
    fun e => co_exists hc hε _ (tz e)
  choose Θ hΘ using hex
  have hadd : ∀ e e', Θ (e + e') = Θ e + Θ e' := fun e e' => by
    have h := co_mul hc hε (tz e) (tz e') (hΘ e) (hΘ e')
    have h2 := hΘ (e + e')
    rw [M.add] at h2
    exact co_unique h2 h
  have hsmul : ∀ (c : Ω) e, Θ (c • e) = c • Θ e := fun c e => by
    have e1 : M.pt (c • e) = LieEx.hom ξ (c • (LinearMap.id : Ω →ₗ[Ω] Ω)) ≫ M.pt e :=
      Over.OverMorphism.ext (M.smul c e)
    have h2 := hΘ (c • e)
    rw [e1] at h2
    exact co_unique h2 (co_smul c (hΘ e))
  have hinj : Function.Injective Θ := fun e e' h =>
    M.inj (co_inj hd (hΘ e) (h ▸ hΘ e'))
  have hsurj : Function.Surjective Θ := fun y => by
    obtain ⟨v, hz, hv⟩ := co_onto hc hε hd y
    obtain ⟨e, rfl⟩ := M.onto v ((LieEx.isTanAt_iff ξ G _).2 hz)
    exact ⟨e, co_unique (hΘ e) hv⟩
  let Θl : E ≃ₗ[Ω] (Fin g → Ω) := LinearEquiv.ofBijective
    { toFun := Θ, map_add' := hadd, map_smul' := hsmul } ⟨hinj, hsurj⟩
  let Bs : Module.Basis (Fin g) Ω E := (Pi.basisFun Ω (Fin g)).map Θl.symm
  have hrepr : ∀ e i, Bs.repr e i = Θ e i := fun e i => by
    simp [Bs, Θl]
    rfl
  refine ⟨Bs, fun q εq hq hεq => ?_⟩
  have hgen := LieCarrier.genMap_fromSpecStalk q
  ext e
  rw [(lieLat_carrier X G Ω ξ E M q).1 e, LatDual.mem_span_basis_iff]
  subst hεq
  simp only [hrepr]
  exact tan_iff (genMap ξ q) hgen hc hd hq (Θ e) (M.pt e) (hΘ e)
end GlobalTheory.CompanionTheory.Ar.LieVB
