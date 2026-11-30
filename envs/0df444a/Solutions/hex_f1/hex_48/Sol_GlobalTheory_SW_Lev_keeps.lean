-- Prove2me | solution 1 for GlobalTheory.SW.Lev.keeps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:30:37.460151+00:00
-- url     : https://prove2.me/submissions/0e12d852-81d7-4467-8629-d1cc2ec02840

import Mathlib
import Definitions.hex_5f.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsSystem
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_08.hex_80.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ExistsIntMulIntegral
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Theorems.hex_2d.hex_cd.Thm_GlobalTheory_SW_Lev_le_loc
import Theorems.hex_30.hex_b0.Thm_GlobalTheory_SW_Lev_loc_mono
import Theorems.hex_23.hex_78.Thm_GlobalTheory_SW_Lev_loc_loc
import Theorems.hex_56.hex_8b.Thm_GlobalTheory_SW_Lev_exists_mul_of_fg
import Theorems.hex_9f.hex_c7.Thm_GlobalTheory_SW_Lev_mem_of_loc
import Theorems.hex_c0.hex_0c.Thm_GlobalTheory_SW_Lev_nakayama
import Theorems.hex_84.hex_46.Thm_GlobalTheory_SW_Lev_mem_mapL
import Theorems.hex_67.hex_ce.Thm_GlobalTheory_SW_Lev_cong_iff
import Theorems.hex_91.hex_16.Thm_GlobalTheory_SW_Lev_cong_of_red
import Theorems.hex_9f.hex_df.Thm_GlobalTheory_SW_Lev_red_one
import Theorems.hex_35.hex_f7.Thm_GlobalTheory_SW_Lev_exists_lift
import Theorems.hex_2e.hex_c0.Thm_GlobalTheory_SW_Lev_red_comb
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Complex NumberField MeasureTheory GlobalTheory GlobalTheory.SW GlobalTheory.ThFr ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD
open scoped ComplexConjugate ComplexOrder Real Classical
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (omegaStd)
open GlobalTheory GlobalTheory.SW GlobalTheory.SW.Lev
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable (D : Level X)
variable {D}
namespace GlobalTheory.SW.Lev
theorem _root_.solution {γ : GL (Fin r) E} {k : GL (Fin r) (𝓞 E ⧸ D.𝔪)}
    (h : D.Red (fun i => lin γ (D.β i)) k) :
    ∃ s, IsCoprime (Ideal.span {s}) D.𝔪 ∧ (∀ v ∈ X.Λ, s • lin γ v ∈ X.Λ) ∧
      ∀ v ∈ X.Λ, s • lin γ⁻¹ v ∈ X.Λ := by
  have h1 : mapL γ X.Λ ≤ loc D.𝔪 X.Λ := by
    obtain ⟨s, hs, hN⟩ := nakayama X.Λ_fg D.β_span
    rintro _ ⟨v, hv, rfl⟩
    refine loc_loc hs ?_
    change s • lin γ v ∈ _
    rw [← map_smul]
    refine (Submodule.span_le (p := (loc D.𝔪 X.Λ).comap (lin γ))).2 ?_ (hN v hv)
    rintro _ ⟨i, rfl⟩
    obtain ⟨a, -, h⟩ := h
    have := add_mem (loc_mono Submodule.smul_le_right (cong_iff.1 (h i)))
      (le_loc _ (X.Λ.sum_mem (t := Finset.univ) fun j _ => X.Λ.smul_mem (a j i) (D.β_mem j)))
    rwa [sub_add_cancel] at this
  have h2 : X.Λ ≤ mapL γ X.Λ ⊔ D.𝔪 • X.Λ := by
    refine D.β_span.trans (sup_le (Submodule.span_le.2 ?_) le_sup_right)
    rintro _ ⟨i, rfl⟩
    refine mem_of_loc (D.β_mem i) le_sup_right ?_
    obtain ⟨b, hb⟩ := exists_lift k⁻¹
    have h3 := red_comb h hb
    rw [mul_inv_cancel] at h3
    have := add_mem (loc_mono (le_sup_right (a := mapL γ X.Λ))
      (cong_iff.1 (cong_of_red red_one h3 i)))
      (le_loc _ (Submodule.mem_sup_left ((mapL γ X.Λ).sum_mem (t := Finset.univ) fun j _ =>
        (mapL γ X.Λ).smul_mem (b j i) (x := lin γ (D.β j)) ⟨_, D.β_mem j, rfl⟩)))
    rwa [sub_add_cancel] at this
  obtain ⟨s, hs, h1⟩ := exists_mul_of_fg (X.Λ_fg.map _) h1
  obtain ⟨t, ht, h2⟩ := nakayama X.Λ_fg h2
  refine ⟨s * t, cop_mul hs ht, fun v hv => ?_, fun v hv => ?_⟩
  · rw [mul_comm, mul_smul]; exact X.Λ.smul_mem _ (h1 _ ⟨v, hv, rfl⟩)
  · rw [mul_smul, ← map_smul]; exact X.Λ.smul_mem _ (mem_mapL.1 (h2 v hv))
end GlobalTheory.SW.Lev
