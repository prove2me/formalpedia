-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.exists_lieFunctional
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:16:48.715424+00:00
-- url     : https://prove2.me/submissions/3ccda9c5-b41b-4151-8275-f018bdaf9514

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_18.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRingStatement
import Definitions.hex_db.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelIsBaseChangeStatement
import Definitions.hex_26.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeRegularAtLocalPoint
import Theorems.hex_13.hex_f8.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_LieFun_castLie_left
import Theorems.hex_65.hex_e0.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_unique
import Theorems.hex_d2.hex_b9.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_Extends_unique
import Theorems.hex_96.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_ValAt_unique
import Theorems.hex_c7.hex_93.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_unique
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_d3.hex_2a.Thm_GlobalTheory_T_lie_lattice_eval_at_local_ring
import Theorems.hex_82.hex_9b.Thm_GlobalTheory_T_lie_model_isBaseChange
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt
open GlobalTheory.CompanionTheory.Ar.RootHt.LieFun GlobalTheory.CompanionTheory.Ar.LieTangent
namespace GlobalTheory.CompanionTheory.Ar.RootHt
theorem _root_.solution : ∀ (X : Scheme.{0}) (G : Over X) [GrpObj G] [IsCommMonObj G] [Smooth G.hom] (Ω : Type) [Field Ω] (ξ : Sp Ω ⟶ X)
    (Li : Type) [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li) (R : Type) [CommRing R] [IsLocalRing R]
    (z : Sp R ⟶ X) (h : genPt ξ ⤳ centre z) (ER : Type) [AddCommGroup ER] [Module R ER] (MR : LieModel G z ER)
    (f : Module.Dual Ω Li), IsCptGen ξ → (∀ e ∈ M.lat ⟨centre z, h⟩, f e ∈ regAt ξ ⟨centre z, h⟩) →
    ∃ g : ER →ₗ[R] R, ∀ (e : Li) (x : ER) (u : R), M.ValAt z e (MR.pt x) → ValAt ξ z (f e) u → g x = u := by
  intro X G _ _ _ Ω _ ξ Li _ _ M R _ _ z h ER _ _ MR f hξ hf
  obtain ⟨ev, hev, hlin, -⟩ := GlobalTheory.T.lie_lattice_eval_at_local_ring X G Ω ξ Li M R z h ER MR hξ inferInstance
  let ψ : X.presheaf.stalk (centre z) →+* R := (Scheme.stalkClosedPointTo z).hom
  letI : Algebra (X.presheaf.stalk (centre z)) R := ψ.toAlgebra
  letI : Module (X.presheaf.stalk (centre z)) ER := Module.compHom ER ψ
  haveI : IsScalarTower (X.presheaf.stalk (centre z)) R ER :=
    ⟨fun s r x => by
      change (ψ s * r) • x = ψ s • r • x
      rw [mul_smul]⟩
  letI : Module (X.presheaf.stalk (centre z)) (Stalk M ⟨centre z, h⟩) := Stalk.module M ⟨centre z, h⟩
  have hgi : Function.Injective (genMap ξ ⟨centre z, h⟩) := hξ.inj ⟨centre z, h⟩

  let j : Stalk M ⟨centre z, h⟩ →ₗ[X.presheaf.stalk (centre z)] ER :=
    { toFun := fun e => ev ⟨e.val, e.mem⟩
      map_add' := fun e e' => ev.map_add ⟨e.val, e.mem⟩ ⟨e'.val, e'.mem⟩
      map_smul' := fun s e => hlin ⟨genMap ξ ⟨centre z, h⟩ s, s, rfl⟩ (ψ s) ⟨e.val, e.mem⟩ ⟨h, s, rfl, rfl⟩ }
  have hbc : IsBaseChange R j := by
    refine GlobalTheory.T.lie_model_isBaseChange X G (X.presheaf.stalk (centre z)) R (X.fromSpecStalk (centre z)) (Stalk M ⟨centre z, h⟩) ER
      (stalkLie hξ M ⟨centre z, h⟩) (castLie (spec_centre z).symm MR) j fun e => ?_
    obtain ⟨h', v, hv, hw⟩ := (hev e.val (ev ⟨e.val, e.mem⟩)).2 ⟨e.mem, rfl⟩
    have hvv : v = e.tan := hv.unique (hξ.inj _) e.tan_spec
    subst hvv
    show ((castLie (spec_centre z).symm MR).pt (j e)).left ≫ 𝟙 G.left = _
    rw [Category.comp_id, castLie_left]
    exact hw
  have hs : ∀ e : Stalk M ⟨centre z, h⟩, ∃ s, genMap ξ ⟨centre z, h⟩ s = f e.val := fun e => hf e.val e.mem
  choose σ hσ using hs
  let f' : Stalk M ⟨centre z, h⟩ →ₗ[X.presheaf.stalk (centre z)] R :=
    { toFun := fun e => ψ (σ e)
      map_add' := fun e e' => by
        have : σ (e + e') = σ e + σ e' := hgi (by simp [hσ])
        rw [this, map_add]
      map_smul' := fun s e => by
        have : σ (s • e) = s * σ e := hgi (by
          rw [hσ, map_mul, hσ]
          show f (genMap ξ ⟨centre z, h⟩ s • e.val) = _
          rw [map_smul, smul_eq_mul])
        rw [this, map_mul]
        rfl }
  refine ⟨hbc.lift f', fun e x u hV hU => ?_⟩
  obtain ⟨he, rfl⟩ := (hev e x).1 hV
  obtain ⟨h2, s, hs1, hs2⟩ := hU
  let e' : Stalk M ⟨centre z, h⟩ := ⟨e, he⟩
  have h3 : hbc.lift f' (j e') = f' e' := hbc.lift_eq f' e'
  have h4 : σ e' = s := hgi ((hσ e').trans hs1.symm)
  have h5 : f' e' = ψ (σ e') := rfl
  rw [h4] at h5
  exact (h3.trans h5).trans hs2
end GlobalTheory.CompanionTheory.Ar.RootHt
