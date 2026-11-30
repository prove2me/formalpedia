-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.exists_chartBundle_of_isVB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:47:10.928695+00:00
-- url     : https://prove2.me/submissions/d91844a9-534d-438c-a09f-e42bc6609d06

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Theorems.hex_b5.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_mem_regAt_of_mem
import Theorems.hex_7a.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_pow_mul_mem
import Theorems.hex_cb.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_cover
import Theorems.hex_02.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_smul_mem_lat
import Theorems.hex_08.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_coord_mem
import Theorems.hex_f7.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_coords
import Theorems.hex_7a.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_frameOpen_cover
import Theorems.hex_9d.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_frame_mem
import Theorems.hex_f6.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_pow_smul_sec
import Theorems.hex_a3.hex_80.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_mem_sec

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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar
open ChartTie
namespace GlobalTheory.CompanionTheory.Ar
theorem _root_.solution : ∀ (X : Scheme.{0}) (Ω : Type) [Field Ω] (ξ : Spec (CommRingCat.of Ω) ⟶ X)
    (E : Type) [AddCommGroup E] [Module Ω E] (κ : Type) (x : κ → Ω) (L : Lat ξ E) (r : ℕ),
    CoordTie ℤ ξ x → L.IsVB r ⊤ → ∃ W : ChartBundle ℤ x r E, L.IsChartOf x W.lat := by
  intro X Ω _ ξ E _ _ κ x L r hT hv
  refine ⟨{ lat := sec L x, stable := ?_, frame := ?_, overlap := ?_ }, fun c _ e => mem_sec⟩
  · intro i a ha e he
    exact mem_sec.2 fun p hp => smul_mem_lat L (mem_regAt_of_mem hT ha hp) (mem_sec.1 he p hp)
  · intro c hc
    obtain ⟨k, f, g, hf, hg, hsum, hl⟩ := exists_cover hT hc (FrameOpen L r) fun p _ => frameOpen_cover hv p
    refine ⟨k, f, g, hf, hg, hsum, fun l => ?_⟩
    obtain ⟨V, ⟨b, hb, hspan, hfr⟩, hV⟩ := hl l
    refine ⟨b, hb, hspan, fun e => ⟨?_, ?_⟩⟩
    · rintro ⟨n, hn⟩
      obtain ⟨a, hae⟩ := exists_coords hspan e
      refine ⟨a, fun q => exists_pow_mul_mem hT hc (hf l) fun p hp hu => ?_, hae⟩
      have h0 : f l ≠ 0 := hu.1
      have h1 : e = ((f l)⁻¹) ^ n • f l ^ n • e := by
        rw [smul_smul, ← mul_pow, inv_mul_cancel₀ h0, one_pow, one_smul]
      have h2 : e ∈ L p := by
        rw [h1]
        exact smul_mem_lat L (pow_mem hu.2.2 _) (mem_sec.1 hn p hp)
      rw [(hfr p (hV p hp hu)).2, hae] at h2
      exact coord_mem hb h2 q
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨N, hN⟩ := exists_pow_smul_sec hT hc hv (hf l) (e := ∑ q, a q • b q) fun p hp hu => by
        refine sum_mem fun q _ => smul_mem_lat L ?_ (frame_mem (hfr p (hV p hp hu)) q)
        obtain ⟨n, hn⟩ := ha q
        have h0 : f l ≠ 0 := hu.1
        have h1 : a q = ((f l)⁻¹) ^ n * (f l ^ n * a q) := by
          rw [← _root_.mul_assoc, ← mul_pow, inv_mul_cancel₀ h0, one_pow, _root_.one_mul]
        rw [h1]
        exact mul_mem (pow_mem hu.2.2 _) (mem_regAt_of_mem hT hn hp)
      exact ⟨N, mem_sec.2 hN⟩
  · intro i j hi hj e he
    have hf : x i / x j ∈ chartRing ℤ x j := Algebra.subset_adjoin ⟨i, rfl⟩
    obtain ⟨N, hN⟩ := exists_pow_smul_sec hT hj hv hf (e := e) fun p hp hu => by
      refine mem_sec.1 he p ⟨hi, fun c' => ?_⟩
      have h1 : x c' / x i = (x c' / x j) * (x i / x j)⁻¹ := by
        field_simp
      rw [h1]
      exact mul_mem (hp.2 c') hu.2.2
    exact ⟨N, mem_sec.2 hN⟩
end GlobalTheory.CompanionTheory.Ar
