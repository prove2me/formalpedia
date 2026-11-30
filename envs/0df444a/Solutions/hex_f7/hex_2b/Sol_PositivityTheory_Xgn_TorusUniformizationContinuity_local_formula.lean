-- Prove2me | solution 1 for PositivityTheory.Xgn.TorusUniformizationContinuity.local_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T14:55:32.608726+00:00
-- url     : https://prove2.me/submissions/a1f4bfa3-d833-49e6-ba6a-9906730d87a0

import Mathlib
import Definitions.hex_1b.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ToXQFst
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_e1.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundle
import Definitions.hex_b9.hex_74.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionalSpecializes
import Definitions.hex_a5.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsClosureCoords
import Definitions.hex_d4.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelPullbackEquivalence
import Definitions.hex_9d.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCocharacterLieModel
import Definitions.hex_89.hex_13.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_TorusUniformizationContinuous
import Theorems.hex_01.hex_94.Thm_PositivityTheory_Xgn_TorusUniformizationContinuity_core_sum
import Theorems.hex_4a.hex_85.Thm_PositivityTheory_Xgn_TorusUniformizationContinuity_span_tr
import Theorems.hex_5e.hex_db.Thm_PositivityTheory_Xgn_TorusUniformizationContinuity_isTan_comp
import Theorems.hex_5b.hex_4e.Thm_PositivityTheory_Xgn_TorusUniformizationContinuity_torus_tr
import Theorems.hex_39.hex_0d.Thm_GlobalTheory_CompanionTheory_Ar_IsCtrOf_comp
import Theorems.hex_74.hex_b3.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_exists_tr
import Theorems.hex_9f.hex_04.Thm_GlobalTheory_CompanionTheory_Ar_LieFin_spMap_dual_comp
import Theorems.hex_a9.hex_c5.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_tr
import Theorems.hex_63.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_spMap_dual_comp
import Theorems.hex_ba.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_TorusLie_exists_lieModel_splitTorus
import Theorems.hex_8b.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_TorusUnif_toXQ_fst
import Theorems.hex_b4.hex_2c.Thm_GlobalTheory_CompanionTheory_Ar_lieModel_exists
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CompanionTheory.Ar.TorusUnif.toXQ_fst
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.TorusUnif
open scoped CategoryTheory.Obj
set_option backward.isDefEq.respectTransparency false
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.TorusUniformizationContinuity
open GlobalTheory.CompanionTheory.Ar.LieVB GlobalTheory.CompanionTheory.Ar.RootHt.ArchB GlobalTheory.CompanionTheory.Ar.RootHt.ArchC
namespace PositivityTheory.Xgn.TorusUniformizationContinuity
theorem _root_.solution {X : Scheme.{0}} {Ω : Type} [Field Ω] {K : Type} {J : K → Type}
    {y : (Σ k, J k) → Ω} {ξ : Sp Ω ⟶ X} {G : Over X} [GrpObj G] [IsCommMonObj G] [Smooth G.hom]
    {Li : Type} [AddCommGroup Li] [Module Ω Li] {M : LieModel G ξ Li} (h : LieMetric M y)
    {Z' : Scheme.{0}} {ρ : Z' ⟶ X} {G' : Over Z'} [GrpObj G'] {Φ : G'.left ⟶ G.left} (hΦ : IsGrpPullback G' G ρ Φ)
    {Xc : Type} [AddCommGroup Xc] (u : splitTorus Z' Xc ⟶ G') [IsMonHom u] {r : ℕ}
    (β : Fin r → (Xc →+ ℤ)) (H : (Sp ℂ ⟶ Z') → Matrix (Fin r) (Fin r) ℂ)
    (hH : ∀ (zc : Sp ℂ ⟶ Z') (Mz : LieModel (splitTorus Z' Xc) zc (Xc →+ ℂ)), IsCocharLie Mz →
      ∀ v : Fin r → (epsAt (zc ≫ ρ) ⟶ G), (∀ a, (v a).left = (Mz.pt ((Int.castAddHom ℂ).comp (β a)) ≫ u).left ≫ Φ) →
        H zc = RootHt.gramAt h (zc ≫ ρ) v)
    {R B : Type} [CommRing R] [CommRing B] (x : Sp R ⟶ X) (xV : Sp B ⟶ Z') (φ : R →+* B)
    (hφ : spMap φ ≫ x = xV ≫ ρ) {E : Type} [AddCommGroup E] [Module R E] (MR : LieModel G x E) {n : ℕ}
    (s : Fin n → E) (hs : Submodule.span R (Set.range s) = ⊤) :
    ∃ c : Fin r → Fin n → B, ∀ (g : B →+* ℂ) (z : Sp ℂ ⟶ Z'), spMap g ≫ xV = z →
      ∃ sv : Fin n → (epsAt (z ≫ ρ) ⟶ G), (∀ i, (sv i).left = spMap (dualMap (g.comp φ)) ≫ (MR.pt (s i)).left) ∧
        ∀ a b, H z a b = ∑ i, ∑ j, starRingEnd ℂ (g (c a i)) * g (c b j) * h.ip (z ≫ ρ) (sv i) (sv j) := by
  obtain ⟨E', _, _, ⟨M'⟩⟩ := lieModel_exists X G B (xV ≫ ρ)
  obtain ⟨j, hj⟩ := exists_tr x (xV ≫ ρ) φ hφ MR M'
  obtain ⟨MT, hMT⟩ := TorusLie.exists_lieModel_splitTorus Z' Xc B xV
  have hD : ∀ a, ∃ D : E', M'.pt D = LiePull.tanPts hΦ xV (MT.pt ((Int.castAddHom B).comp (β a)) ≫ u) :=
    fun a => M'.onto _ ((LiePull.isTan_iff hΦ xV _).2 (isTan_comp u _ (MT.tan _)))
  choose D hD using hD
  choose c hc using fun a => span_tr φ hφ MR M' j hj s hs (D a)
  refine ⟨c, fun g z hz => ?_⟩
  obtain ⟨Mz, hMz⟩ := TorusLie.exists_lieModel_splitTorus Z' Xc ℂ z
  obtain ⟨Ec, _, _, ⟨Mc⟩⟩ := lieModel_exists X G ℂ (z ≫ ρ)
  obtain ⟨j', hj'⟩ := exists_tr (xV ≫ ρ) (z ≫ ρ) g (by rw [← Category.assoc, hz]) M' Mc
  refine ⟨fun i => Mc.pt (j' (j (s i))), fun i => ?_, fun a b => ?_⟩
  · rw [hj', hj, ← Category.assoc, spMap_dual_comp]
  have hv := hH z Mz hMz (fun a => Mc.pt (j' (D a))) (fun a => by
    have e : (M'.pt (D a)).left = ((MT.pt ((Int.castAddHom B).comp (β a))).left ≫ u.left) ≫ Φ :=
      congrArg (fun t => t.left) (hD a)
    have e2 : (Mz.pt ((Int.castAddHom ℂ).comp (β a)) ≫ u).left =
        (spMap (dualMap g) ≫ (MT.pt ((Int.castAddHom B).comp (β a))).left) ≫ u.left :=
      congrArg (· ≫ u.left) (torus_tr g hz MT hMT Mz hMz (β a))
    rw [hj', e, e2]
    simp only [Category.assoc])
  obtain ⟨core, hcore⟩ := h.herm (z ≫ ρ) Ec Mc
  have hDs : ∀ a, j' (D a) = ∑ i, g (c a i) • j' (j (s i)) := fun a => by
    rw [← hc a, map_sum]
    exact Finset.sum_congr rfl fun i _ => j'.map_smulₛₗ _ _
  rw [hv]
  change h.ip (z ≫ ρ) (Mc.pt (j' (D a))) (Mc.pt (j' (D b))) = _
  rw [← hcore, hDs, hDs, core_sum]
  simp only [hcore]
end PositivityTheory.Xgn.TorusUniformizationContinuity
