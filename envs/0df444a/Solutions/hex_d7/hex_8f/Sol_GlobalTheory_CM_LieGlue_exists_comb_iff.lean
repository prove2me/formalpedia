-- Prove2me | solution 1 for GlobalTheory.CM.LieGlue.exists_comb_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T13:36:26.252576+00:00
-- url     : https://prove2.me/submissions/b88b3e9a-5fa7-4746-8569-6579e8e1bdb6

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_ad.hex_15.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmCurveBaseChangeComp
import Definitions.hex_9b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemiAbelianHomExtensionUnique
import Definitions.hex_09.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_LieCombBaseChange
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_e5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_UnivChartOfStandardSmooth
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.LieGlue
namespace GlobalTheory.CM.LieGlue
theorem _root_.solution {R K : Type} [CommRing R] [Field K] [Algebra R K] (r : R) (g : Localization.Away r →+* K)
    (hg : g.comp (algebraMap R _) = algebraMap R K) {n : ℕ} (M : Matrix (Fin n) (Fin n) K) (c : Fin n → K) :
    (∃ a : Fin n → Localization.Away r, c = ∑ j, g (a j) • M j) ↔
      ∃ (k : ℕ) (a : Fin n → R), r ^ k • c = ∑ j, a j • M j := by
  have hg' : ∀ x, g (algebraMap R _ x) = algebraMap R K x := fun x => RingHom.congr_fun hg x
  constructor
  · rintro ⟨a, rfl⟩
    obtain ⟨⟨_, k, rfl⟩, h⟩ := IsLocalization.exist_integer_multiples_of_finite (Submonoid.powers r) a
    choose b hb using h
    refine ⟨k, b, ?_⟩
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← algebraMap_smul K (b j), ← hg', hb, ← algebraMap_smul K (r ^ k), smul_smul, ← hg', ← map_mul]
    congr 2
    exact (Algebra.smul_def _ _).symm
  · rintro ⟨k, a, h⟩
    refine ⟨fun j => IsLocalization.Away.invSelf r ^ k * algebraMap R _ (a j), ?_⟩
    have h1 : g (IsLocalization.Away.invSelf r) ^ k * algebraMap R K (r ^ k) = 1 := by
      rw [map_pow, ← mul_pow, ← hg', ← map_mul, _root_.mul_comm, IsLocalization.Away.mul_invSelf, map_one, one_pow]
    rw [← one_smul K c, ← h1, mul_smul, algebraMap_smul, h, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, map_pow, hg', mul_smul, algebraMap_smul]
end GlobalTheory.CM.LieGlue
