-- Prove2me | solution 1 for GlobalTheory.SelfInterImage.imageHeight_exp_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:47:10.017022+00:00
-- url     : https://prove2.me/submissions/770c756f-815a-4ba5-90cf-a86038270b94

import Mathlib
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_ac.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsModelOf
import Definitions.hex_c1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormHeightExpSmul
import Definitions.hex_4d.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsImageHeightUnique
import Definitions.hex_96.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfInterShiftLeOfBase
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_a1.hex_52.Thm_GlobalTheory_CompHt_isImageHeight_imageHeight
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_99.hex_32.Thm_GlobalTheory_HeightShift_isImageHeight_shift
import Theorems.hex_9a.hex_36.Thm_GlobalTheory_ImageHeightUnique_isImageHeight_unique
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_cc.hex_99.Thm_GlobalTheory_Mean4O_ArMod_finrank_pos
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
open GlobalTheory GlobalTheory.SelfInterImage
namespace GlobalTheory.SelfInterImage
theorem _root_.solution {K V Ω : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
    [IsScalarTower (𝓞 K) K V] [Field Ω] [Algebra K Ω] {Nm : (K →+* ℂ) → V → ℝ} {W : Submodule (𝓞 K) V}
    {ev : V →ₗ[K] Ω} {D : ℕ} (hex : ∃ x, IsImageHeight Nm W ev D x) (t : ℝ) :
    imageHeight (fun σ x => Real.exp (-t) * Nm σ x) W ev D = imageHeight Nm W ev D + t := by
  have h1 := GlobalTheory.HeightShift.isImageHeight_shift K V Ω Nm W ev D _ (fun _ => t) (fun _ => rfl)
    (isImageHeight_imageHeight hex)
  have e : (∑ _σ : K →+* ℂ, t) / (Module.finrank ℚ K : ℝ) = t := by
    rw [Finset.sum_const, Finset.card_univ, NumberField.Embeddings.card, nsmul_eq_mul]
    have : (Module.finrank ℚ K : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    field_simp
  rw [e] at h1
  exact GlobalTheory.ImageHeightUnique.isImageHeight_unique (isImageHeight_imageHeight ⟨_, h1⟩) h1
end GlobalTheory.SelfInterImage
