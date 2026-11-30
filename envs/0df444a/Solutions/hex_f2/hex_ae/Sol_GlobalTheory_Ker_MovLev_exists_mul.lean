-- Prove2me | solution 1 for GlobalTheory.Ker.MovLev.exists_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:10:19.083402+00:00
-- url     : https://prove2.me/submissions/758d8e14-7dfd-427b-8fb6-90bf501b7b5d

import Mathlib
import Definitions.hex_5b.hex_31.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsWeakOfDatum
import Definitions.hex_47.hex_16.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsHeatZero
import Definitions.hex_ef.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_AdelicUnitaryLatticeSelfDualTraceForm
import Definitions.hex_4c.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsLatticeRationalVectorsInAdelicTranslate
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_RationalUnitaryGroupStructure
import Definitions.hex_71.hex_78.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_FiniteAdelicLatticeTransportLaws
import Definitions.hex_f2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsCommonSmulMem
import Definitions.hex_da.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_SelfDualLatticesAtLevel
import Theorems.hex_26.hex_a0.Thm_GlobalTheory_Ker_MovLev_exists_mul_of_fg
import Theorems.hex_82.hex_55.Thm_GlobalTheory_Ker_MovLev_mul_at
import Theorems.hex_dd.hex_c6.Thm_GlobalTheory_Ker_MovLev_sub_at
import Theorems.hex_9f.hex_c2.Thm_GlobalTheory_Ker_MovLev_one_at
import Theorems.hex_1f.hex_77.Thm_GlobalTheory_Ker_MovLev_idem_at
import Theorems.hex_8d.hex_b9.Thm_GlobalTheory_Ker_MovLev_coe_int
import Theorems.hex_53.hex_40.Thm_GlobalTheory_Ker_MovLev_exists_clear
import Theorems.hex_d4.hex_a7.Thm_GlobalTheory_Ker_MovLev_hat_int
import Theorems.hex_60.hex_39.Thm_GlobalTheory_Ker_MovLev_fv_int
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c6.hex_8d.Thm_GlobalTheory_AdLat_Translate_fv_mem_hat
import Theorems.hex_fd.hex_83.Thm_GlobalTheory_AdLat_hat_rational_points_and_approx
import Theorems.hex_56.hex_8b.Thm_GlobalTheory_SW_Lev_exists_mul_of_fg
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Ker GlobalTheory.Ker.MovLev
open NumberField IsDedekindDomain GlobalTheory.AdLat GlobalTheory.AdLat.Translate
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes (Af singleV)
open scoped TensorProduct Matrix Classical
variable {F : Type} [Field F] [NumberField F]
variable {E : Type} [Field E] [Algebra F E] {n : ℕ}
variable [NumberField E]
namespace GlobalTheory.Ker.MovLev
theorem _root_.solution (P : Submonoid (𝓞 F)) (I : Ideal (𝓞 F))
    (hP : ∀ v : HeightOneSpectrum (𝓞 F), ¬ I ≤ v.asIdeal → ∃ s ∈ P, s ∈ v.asIdeal)
    {L Λ : Submodule (𝓞 E) (Fin n → E)} (hL : L.FG) (hΛ : Λ.FG) (hs : Submodule.span E (Λ : Set (Fin n → E)) = ⊤)
    (h : ∀ z ∈ hat F (L : Set (Fin n → E)), algebraMap (Af F) (RA F E) (idem I) • z ∈ hat F (Λ : Set (Fin n → E))) :
    ∃ s ∈ P, ∀ v ∈ L, algebraMap (𝓞 F) (𝓞 E) s • v ∈ Λ := by
  obtain ⟨h1, -, -, h4⟩ := GlobalTheory.AdLat.hat_rational_points_and_approx F E n Λ hΛ hs
  obtain ⟨_, ⟨s, hs, rfl⟩, H⟩ := exists_mul_of_fg (P.map (algebraMap (𝓞 F) (𝓞 E))) (L' := Λ) hL fun x hx => by
    obtain ⟨d, hd, hx'⟩ := h4 (fv F x)
    obtain ⟨s, hs, hv⟩ := exists_clear P ((1 - idem I) * algebraMap F (Af F) (d : F)⁻¹) fun v => by
      by_cases hv : I ≤ v.asIdeal
      · left
        rw [mul_at, sub_at, idem_at, if_pos hv, one_at, sub_self, zero_mul]
        exact zero_mem _
      · exact Or.inr (hP v hv)
    refine ⟨_, ⟨s, hs, rfl⟩, (h1 _).1 ?_⟩
    rw [fv_int]
    have e := add_mem (hat_int (coe_int s) (h _ (fv_mem_hat hx))) (hat_int hv hx')
    convert e using 1
    have hd' : (d : F) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
    have hd2 : algebraMap (Af F) (RA F E) (algebraMap F (Af F) (d : F)⁻¹) * (d : RA F E) = 1 := by
      rw [← map_natCast (algebraMap (Af F) (RA F E)), ← map_natCast (algebraMap F (Af F)), ← map_mul, ← map_mul,
        inv_mul_cancel₀ hd', map_one, map_one]
    rw [← Nat.cast_smul_eq_nsmul (RA F E), smul_smul, smul_smul, ← add_smul, map_mul, map_mul, mul_assoc, mul_assoc,
      hd2, map_sub, map_one]
    congr 1; ring
  exact ⟨s, hs, H⟩
end GlobalTheory.Ker.MovLev
