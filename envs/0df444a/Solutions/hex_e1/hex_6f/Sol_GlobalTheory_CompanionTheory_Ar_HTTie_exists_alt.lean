-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.HTTie.exists_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T18:24:54.53116+00:00
-- url     : https://prove2.me/submissions/659fdcc4-15d0-4efe-9ec4-f762e3ea0c85

import Mathlib
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_7c.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenPtSpecializes
import Definitions.hex_2b.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsLieModel
import Definitions.hex_0c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionEqZeroOfValuesStatement
import Definitions.hex_e5.hex_c5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsCharacterSectionStatement
import Definitions.hex_e0.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueTangentDualNumberStatement
import Definitions.hex_d6.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsStalkFractionOfGenericStatement
import Definitions.hex_75.hex_68.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusPointOverFractionFieldStatement
import Definitions.hex_15.hex_66.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorsionLiftIsClosedImmersionStatement
import Definitions.hex_df.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullbackStatement
import Definitions.hex_39.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NatCastSmulMemHtLat
import Theorems.hex_36.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_tors_pt
import Theorems.hex_05.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_tors_inj
import Theorems.hex_62.hex_ac.Thm_GlobalTheory_CompanionTheory_Ar_HTTie_tors_mul
import Theorems.hex_0f.hex_77.Thm_GlobalTheory_finitePartMap_id
import Theorems.hex_a9.hex_03.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_apply
import Theorems.hex_cb.hex_bd.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_Hom_mapPoints_id
import Theorems.hex_01.hex_30.Thm_GroundTheory_PAdicHodge_FiniteFlatGroupScheme_pointsFunctor_obj
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_2e.hex_6b.Thm_P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.finitePartMap_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_apply
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.Hom.mapPoints_id
attribute [local simp] GroundTheory.PAdicHodge.FiniteFlatGroupScheme.pointsFunctor_obj
attribute [local simp] P2M_GlobalTheory_finitePartOver__left_d5a1e4157cb7



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.HTTie
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {G : Over X} [GrpObj G]
  {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T] {Γ' : QFGroup R T}
  {x : Spec (CommRingCat.of R) ⟶ X} {N : ℕ} {i : Γ'.G.left ⟶ G.left} (k : FractionRing R →+* Ω)
variable {L : LB G.left} {e : (Over.mk ξ ⟶ G) → (Over.mk ξ ⟶ G) → Ωˣ}
namespace GlobalTheory.CompanionTheory.Ar.HTTie
theorem _root_.solution [IsCommMonObj G] (hw : GenWeil G L ξ N e) (h : Γ'.IsTorsionAlong G x N i)
    (hk : Spec.map (CommRingCat.ofHom (k.comp (algebraMap R (FractionRing R)))) ≫ x = ξ) (χ : T →* Rˣ) :
    ∃ y : Over.mk ξ ⟶ G, y ^ N = 1 ∧ ∀ t (g : Over.mk ξ ⟶ G), g ^ N = 1 → g.left = ptG k i t →
      (e y g : Ω) = k (algebraMap R _ (χ t : R)) := by
  classical
  let kk := k.comp (algebraMap R (FractionRing R))
  let φ : (Over.mk ξ ⟶ G) → Ωˣ := fun g =>
    if hg : g ^ N = 1 then Units.map kk.toMonoidHom (χ (tors_pt k h hk g hg).choose) else 1
  have hφ : ∀ g t, g ^ N = 1 → g.left = ptG k i t → φ g = Units.map kk.toMonoidHom (χ t) := by
    intro g t hg et
    simp only [φ, dif_pos hg]
    rw [tors_inj k h ((tors_pt k h hk g hg).choose_spec.symm.trans et)]
  obtain ⟨y, hy, hye⟩ := hw.perfect φ (fun g g' hg hg' => by
    obtain ⟨t, ht⟩ := tors_pt k h hk g hg
    obtain ⟨t', ht'⟩ := tors_pt k h hk g' hg'
    rw [hφ _ (t * t') (by rw [mul_pow, hg, hg', _root_.one_mul]) (tors_mul k h hk ht ht'), hφ g t hg ht,
      hφ g' t' hg' ht', map_mul, map_mul])
  refine ⟨y, hy, fun t g hg hgt => ?_⟩
  rw [← hye g hg, hφ g t hg hgt]
  rfl
end GlobalTheory.CompanionTheory.Ar.HTTie
