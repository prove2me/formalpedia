-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.ChartTie.exists_pow_smul_sec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:37:54.132608+00:00
-- url     : https://prove2.me/submissions/aac941ce-c225-4ab2-9273-08b0cb0eaac5

import Mathlib
import Definitions.hex_0c.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsGenericFlag
import Definitions.hex_d7.hex_c3.Def_GroundTheory_HeightsAndTheta_Heights_HodgeLowerBound_FrameDefinitions_Metric
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_eb.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PrimeChartExistsUniquePointStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_2c.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsChartBundle
import Theorems.hex_b5.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_mem_regAt_of_mem
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_unitAt_of_mul
import Theorems.hex_7a.hex_3d.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_pow_mul_mem
import Theorems.hex_cb.hex_a4.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_cover
import Theorems.hex_da.hex_ce.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_unitAt
import Theorems.hex_02.hex_94.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_smul_mem_lat
import Theorems.hex_08.hex_c8.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_coord_mem
import Theorems.hex_f7.hex_5c.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_exists_coords
import Theorems.hex_7a.hex_34.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_frameOpen_cover
import Theorems.hex_9d.hex_63.Thm_GlobalTheory_CompanionTheory_Ar_ChartTie_frame_mem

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
open GlobalTheory.CompanionTheory.Ar.ChartTie
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X} {κ : Type} {x : κ → Ω}
  {c : κ} {E : Type} [AddCommGroup E] [Module Ω E]
namespace GlobalTheory.CompanionTheory.Ar.ChartTie
theorem _root_.solution (hT : CoordTie ℤ ξ x) (hc : x c ≠ 0) {L : Lat ξ E} {r : ℕ} (hv : L.IsVB r ⊤)
    {f : Ω} (hf : f ∈ chartRing ℤ x c) {e : E}
    (he : ∀ p : Cpt ξ, InChart ξ x c p → unitAt ξ p f → e ∈ L p) :
    ∃ N : ℕ, ∀ p : Cpt ξ, InChart ξ x c p → f ^ N • e ∈ L p := by
  obtain ⟨k, g, d, hg, hd, hsum, hl⟩ := exists_cover hT hc (FrameOpen L r) fun p _ => frameOpen_cover hv p
  have key : ∀ l, ∃ N : ℕ, ∀ p : Cpt ξ, InChart ξ x c p → unitAt ξ p (g l) → f ^ N • e ∈ L p := by
    intro l
    obtain ⟨V, ⟨b, hb, hspan, hfr⟩, hV⟩ := hl l
    obtain ⟨a, hae⟩ := exists_coords hspan e
    have h1 : ∀ q, ∃ n : ℕ, (f * g l) ^ n * a q ∈ chartRing ℤ x c := fun q =>
      exists_pow_mul_mem hT hc (mul_mem hf (hg l)) fun p hp hu => by
        have hfp := mem_regAt_of_mem hT hf hp
        have hgp := mem_regAt_of_mem hT (hg l) hp
        have huf : unitAt ξ p f := unitAt_of_mul hfp hgp hu
        have hug : unitAt ξ p (g l) := unitAt_of_mul hgp hfp (by rwa [mul_comm])
        have hmem := he p hp huf
        rw [(hfr p (hV p hp hug)).2, hae] at hmem
        exact coord_mem hb hmem q
    choose n hn using h1
    refine ⟨∑ q, n q, fun p hp hu => ?_⟩
    have hg0 : g l ≠ 0 := hu.1
    have hfrp := hfr p (hV p hp hu)
    rw [hae, Finset.smul_sum]
    refine sum_mem fun q _ => ?_
    have hle : n q ≤ ∑ q, n q := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ q)
    have hA : (f * g l) ^ (∑ q, n q) * a q ∈ chartRing ℤ x c := by
      have e1 : (f * g l) ^ (∑ q, n q) * a q =
          (f * g l) ^ (∑ q, n q - n q) * ((f * g l) ^ n q * a q) := by
        rw [← _root_.mul_assoc, ← pow_add, Nat.sub_add_cancel hle]
      rw [e1]
      exact mul_mem (pow_mem (mul_mem hf (hg l)) _) (hn q)
    have e2 : f ^ (∑ q, n q) • a q • b q =
        (((g l)⁻¹) ^ (∑ q, n q) * ((f * g l) ^ (∑ q, n q) * a q)) • b q := by
      rw [smul_smul]
      congr 1
      rw [mul_pow, inv_pow]
      field_simp
    rw [e2]
    exact smul_mem_lat L (mul_mem (pow_mem hu.2.2 _) (mem_regAt_of_mem hT hA hp)) (frame_mem hfrp q)
  choose N hN using key
  refine ⟨∑ l, N l, fun p hp => ?_⟩
  obtain ⟨l, hl'⟩ := exists_unitAt hT hg hd hsum hp
  have hle : N l ≤ ∑ l, N l := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ l)
  have e1 : f ^ (∑ l, N l) • e = f ^ (∑ l, N l - N l) • f ^ N l • e := by
    rw [smul_smul, ← pow_add, Nat.sub_add_cancel hle]
  rw [e1]
  exact smul_mem_lat L (pow_mem (mem_regAt_of_mem hT hf hp) _) (hN l p hp hl')
end GlobalTheory.CompanionTheory.Ar.ChartTie
