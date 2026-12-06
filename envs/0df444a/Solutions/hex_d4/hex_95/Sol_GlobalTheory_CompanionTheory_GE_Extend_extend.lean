-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GE.Extend.extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T22:26:36.778414+00:00
-- url     : https://prove2.me/submissions/b23e5576-3a16-409d-ab2f-4812c321c90f

import Mathlib
import Definitions.hex_e1.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformVanishing
import Definitions.hex_62.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionSubobject
import Definitions.hex_fb.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SubobjectLeOfAffineCover
import Definitions.hex_e3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuasicoherentSupSections
import Definitions.hex_ce.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IdealPowerSubobjectSections
import Definitions.hex_94.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ArtinReesClosedSystem
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_99.hex_94.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProjectiveCohomology_QcohLocal
import Definitions.hex_f1.hex_ea.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_QcqsPushforward
import Definitions.hex_5d.hex_d4.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_HasFiniteBiproductsModules
import Definitions.hex_af.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedSystemRestrictionOpen
import Theorems.hex_99.hex_e1.Thm_GlobalTheory_CompanionTheory_GE_Extend_mem_secs_extSub
import Theorems.hex_56.hex_26.Thm_GlobalTheory_CompanionTheory_GE_Extend_isClosed_image
import Theorems.hex_93.hex_de.Thm_GlobalTheory_CompanionTheory_GE_Extend_extMap_app_image
import Theorems.hex_c1.hex_5f.Thm_GlobalTheory_CompanionTheory_GE_Extend_extMap_app_eq_zero_of_disjoint
import Theorems.hex_bd.hex_45.Thm_GlobalTheory_CompanionTheory_GE_Extend_qc_extSub
import Theorems.hex_6d.hex_6b.Thm_GlobalTheory_CompanionTheory_GE_Extend_exists_powSub_lift
import Theorems.hex_de.hex_24.Thm_GlobalTheory_CompanionTheory_GE_Extend_le_of_cover
import Theorems.hex_bc.hex_4e.Thm_GlobalTheory_CompanionTheory_GE_Comb_secs_eq_univ_of_supportedIn
import Theorems.hex_34.hex_8f.Thm_GlobalTheory_CompanionTheory_GE_Comb_secs_mono
import Theorems.hex_fa.hex_7a.Thm_GlobalTheory_CompanionTheory_GE_Comb_secs_sys_univ
import Theorems.hex_82.hex_76.Thm_GlobalTheory_CompanionTheory_GE_Comb_supportedIn_of_secs_eq_univ
import Theorems.hex_da.hex_8f.Thm_GlobalTheory_CompanionTheory_GE_ImageOpen_map_mem_secs_powSub
import Theorems.hex_52.hex_7e.Thm_GlobalTheory_CompanionTheory_GE_closedSys_pow
import Theorems.hex_df.hex_14.Thm_GlobalTheory_CompanionTheory_GE_supsecs
import Theorems.hex_2f.hex_dd.Thm_GlobalTheory_QCoh_IsFlatOver_restrict
import Theorems.hex_45.hex_60.Thm_GroundTheory_Arith_SchemeCoh_IsBasisOn_restrict
import Theorems.hex_33.hex_98.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_univ
import Theorems.hex_4f.hex_d1.Thm_GroundTheory_Arith_SchemeCoh_mem_range_app_iff
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.Extend
namespace GlobalTheory.CompanionTheory.GE.Extend
theorem _root_.solution : ∀ {A : Type} [CommRing A] [IsNoetherianRing A] (I : Ideal A) {X : Scheme.{0}} [X.Over (Spec (.of A))] [IsProper (X ↘ Spec (.of A))] (O : X.Opens), letI : (O : Scheme.{0}).Over (Spec (.of A)) := ⟨O.ι ≫ (X ↘ Spec (.of A))⟩; ∀ {P : X.Modules} {E : (O : Scheme.{0}).Modules}, IsCoherent P → IsCoherent E → ∀ f : P.restrict O.ι ⟶ E, Epi f → ∀ S : ℕ → Subobject E, ClosedSys I E S → ∀ T : (O : Scheme.{0}).IdealSheafData, IsProper (T.subschemeι ≫ ((O : Scheme.{0}) ↘ Spec (.of A))) → Scheme.Modules.SupportedIn (cokernel (S 0).arrow) (T.support : Set (O : Scheme.{0})) → IsClosed (O.ι '' (T.support : Set (O : Scheme.{0}))) ∧ ∃ Sb : ℕ → Subobject P, ClosedSys I P Sb ∧ (∀ e (W : (O : Scheme.{0}).Opens), IsAffineOpen W → ∀ x : Γ(P, O.ι ''ᵁ W), x ∈ secs (Sb e) (O.ι ''ᵁ W) ↔ f.app W ((P.restrictAppIso O.ι W).inv x) ∈ secs (S e) W) ∧ ∀ e (V : X.Opens), Disjoint (V : Set X) (O.ι '' (T.support : Set (O : Scheme.{0}))) → secs (Sb e) V = Set.univ := by
  intro A _ _ I X _ _ O
  letI : (O : Scheme.{0}).Over (Spec (.of A)) := ⟨O.ι ≫ (X ↘ Spec (.of A))⟩
  intro P E hP hE f hf S hS T hT hsupp
  haveI := hP.1
  haveI := hE.1
  have hZ := isClosed_image (A := A) O T hT
  set Z : Set X := O.ι '' (T.support : Set (O : Scheme.{0})) with hZdef
  have hZO : Z ⊆ (O : Set X) := by
    rintro _ ⟨y, -, rfl⟩
    rw [← Scheme.Opens.range_ι]
    exact ⟨y, rfl⟩

  have hsuppe : ∀ e, Scheme.Modules.SupportedIn (cokernel (S e).arrow) (T.support : Set (O : Scheme.{0})) :=
    fun e => Comb.supportedIn_of_secs_eq_univ hE.1 (hS.qcoh e) fun U hU hd =>
      Comb.secs_sys_univ hS hE.1 hU (Comb.secs_eq_univ_of_supportedIn hE.1 (hS.qcoh 0) hsupp hU hd) e
  let Sb : ℕ → Subobject P := fun e => extSub O f (S e)
  have hq : ∀ e, ((Sb e : Subobject P) : X.Modules).IsQuasicoherent :=
    fun e => qc_extSub (A := A) O hE f (S e) (hS.qcoh e)
  have hchar : ∀ e (W : (O : Scheme.{0}).Opens), IsAffineOpen W → ∀ x : Γ(P, O.ι ''ᵁ W),
      x ∈ secs (Sb e) (O.ι ''ᵁ W) ↔ f.app W ((P.restrictAppIso O.ι W).inv x) ∈ secs (S e) W := by
    intro e W hW x
    haveI := hS.qcoh e
    rw [mem_secs_extSub, extMap_app_image]
    exact (mem_range_app_iff (S e).arrow hW _).symm
  have huniv : ∀ e (V : X.Opens), Disjoint (V : Set X) Z → secs (Sb e) V = Set.univ := by
    intro e V hV
    refine Set.eq_univ_of_forall fun x => ?_
    rw [mem_secs_extSub]
    exact extMap_app_eq_zero_of_disjoint O f (S e) (hsuppe e) V hV x
  have hpowq : ∀ e, ((powSub I P (e + 1) : Subobject P) : X.Modules).IsQuasicoherent :=
    fun e => (closedSys_pow I P).qcoh e
  have hpow : ∀ e, powSub I P (e + 1) ≤ Sb e := by
    intro e
    refine le_of_cover O hZ hZO _ _ (hpowq e) (hq e) (fun W hW x hx => ?_)
      (fun U _ hU x _ => by rw [huniv e U hU]; trivial)
    rw [hchar e W hW]
    exact Comb.secs_mono (hS.pow_le e) W (ImageOpen.map_mem_secs_powSub I O hP.1 hE.1 f (e + 1) W hW x hx)
  have hsup : ∀ e, (((Sb (e + 1) ⊔ powSub I P (e + 1)) : Subobject P) : X.Modules).IsQuasicoherent ∧
      ∀ V : X.Opens, IsAffineOpen V → secs (Sb (e + 1) ⊔ powSub I P (e + 1)) V =
        {x | ∃ s ∈ secs (Sb (e + 1)) V, ∃ t ∈ secs (powSub I P (e + 1)) V, x = s + t} :=
    fun e => supsecs hP.1 _ _ (hq (e + 1)) (hpowq e)
  refine ⟨hZ, Sb, ⟨hq, hpow, fun e => le_antisymm ?_ ?_⟩, hchar, huniv⟩
  · refine le_of_cover O hZ hZO _ _ (hq e) (hsup e).1 (fun W hW x hx => ?_) (fun U hU hd x _ => ?_)
    · have hW' : IsAffineOpen (O.ι ''ᵁ W) := hW.image_of_isOpenImmersion O.ι
      rw [hchar e W hW, hS.succ e,
        (supsecs hE.1 _ _ (hS.qcoh (e + 1)) ((closedSys_pow I E).qcoh e)).2 W hW] at hx
      obtain ⟨s, hs, t, ht, hst⟩ := hx
      obtain ⟨t', ht', hft'⟩ := exists_powSub_lift I O hP.1 hE.1 f hf (e + 1) W hW t ht
      rw [(hsup e).2 _ hW']
      refine ⟨x - t', ?_, t', ht', by abel⟩
      rw [hchar (e + 1) W hW, map_sub, map_sub, hft', hst, add_sub_cancel_right]
      exact hs
    · rw [(hsup e).2 U hU]
      refine ⟨x, by rw [huniv (e + 1) U hd]; trivial, 0, ⟨0, map_zero _⟩, (add_zero x).symm⟩
  · refine sup_le ?_ (hpow e)
    refine le_of_cover O hZ hZO _ _ (hq (e + 1)) (hq e) (fun W hW x hx => ?_)
      (fun U _ hU x _ => by rw [huniv e U hU]; trivial)
    rw [hchar e W hW]
    rw [hchar (e + 1) W hW] at hx
    exact Comb.secs_mono ((hS.succ e).symm ▸ le_sup_left) W hx
end GlobalTheory.CompanionTheory.GE.Extend
