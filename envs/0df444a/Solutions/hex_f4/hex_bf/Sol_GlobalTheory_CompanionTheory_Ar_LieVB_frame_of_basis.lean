-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieVB.frame_of_basis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:21:18.640518+00:00
-- url     : https://prove2.me/submissions/4d695121-cfb5-4b00-8d3c-1fbadaaa9810

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_22.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelExistsUniqueSemilinearStatement
import Definitions.hex_b4.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFiniteBaseChangeStatement
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Theorems.hex_a9.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_tr
import Theorems.hex_63.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_spMap_dual_comp
import Theorems.hex_a1.hex_a0.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_pt_left_inj
import Theorems.hex_f8.hex_15.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_basis_tr
import Theorems.hex_07.hex_66.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_mem_span_range
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_74.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_exists_tr
import Theorems.hex_66.hex_7b.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_pt_left_inj
import Theorems.hex_9f.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_dual_comp
import Theorems.hex_b9.hex_c0.Thm_GlobalTheory_CompanionTheory_Ar_LieModel_mem_lat_iff
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieVB
open GlobalTheory.CompanionTheory.Ar.LieTangent
variable {X : Scheme.{0}} {G : Over X} [GrpObj G]
variable [Smooth G.hom]
variable [IsCommMonObj G]
namespace GlobalTheory.CompanionTheory.Ar.LieVB
theorem _root_.solution {R : Type} [CommRing R] (x : Sp R ⟶ X) {F : Type} [AddCommGroup F] [Module R F]
    (MR : LieModel G x F) {n : ℕ} (b : Module.Basis (Fin n) R F) {Ω : Type} [Field Ω] (ξ : Sp Ω ⟶ X)
    {E : Type} [AddCommGroup E] [Module Ω E] (M : LieModel G ξ E) (φ : R →+* Ω) (hφ : spMap φ ≫ x = ξ) :
    ∃ c : Fin n → E, LinearIndependent Ω c ∧ Submodule.span Ω (Set.range c) = ⊤ ∧
      ∀ (q : Cpt ξ) (ψ : R →+* X.presheaf.stalk q.1), spMap ψ ≫ x = X.fromSpecStalk q.1 →
        (genMap ξ q).comp ψ = φ → M.lat.IsFrameAt c q := by
  obtain ⟨j, B, hB, hj⟩ := basis_tr φ x ξ hφ MR M b
  have hc : (fun k => j (b k)) = B := funext fun k => (hB k).symm
  refine ⟨fun k => j (b k), ?_, ?_, fun q ψ hψ hg => ?_⟩
  · rw [hc]; exact B.linearIndependent
  · rw [hc]; exact B.span_eq
  refine ⟨by rw [hc]; exact B.linearIndependent, ?_⟩
  obtain ⟨Fq, _, _, ⟨Mq⟩⟩ := lieModel_exists X G (X.presheaf.stalk q.1) (X.fromSpecStalk q.1)
  obtain ⟨β, Bq, hBq, hβ⟩ := basis_tr (A := X.presheaf.stalk q.1) ψ x (X.fromSpecStalk q.1) hψ MR Mq b
  obtain ⟨jq, hjq⟩ := exists_tr (A := X.presheaf.stalk q.1) (X.fromSpecStalk q.1) ξ (genMap ξ q)
    (spec_genMap ξ q) Mq M
  have hcomp : ∀ e, jq (β e) = j e := fun e => pt_left_inj M (by
    rw [hjq, hβ, ← Category.assoc, spMap_dual_comp, hg, hj])
  have hcq : (fun k => j (b k)) = fun k => jq (Bq k) := funext fun k => by rw [hBq, hcomp]
  refine le_antisymm (fun e he => ?_) (Submodule.span_le.2 ?_)
  · obtain ⟨v, hv⟩ := (M.mem_lat_iff q e).1 he
    obtain ⟨y, rfl⟩ := Mq.onto v hv.1
    have hy : e = jq y := pt_left_inj M (hv.2.trans (hjq y).symm)
    rw [hy, hcq]
    exact mem_span_range (genMap ξ q) Bq jq y
  · rintro _ ⟨k, rfl⟩
    exact (M.mem_lat_iff q _).2 ⟨Mq.pt (β (b k)), Mq.tan _, by
      change (M.pt (j (b k))).left = _
      rw [← hcomp]
      exact hjq _⟩
end GlobalTheory.CompanionTheory.Ar.LieVB
