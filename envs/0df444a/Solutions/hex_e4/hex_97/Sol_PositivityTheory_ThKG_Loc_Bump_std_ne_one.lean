-- Prove2me | solution 1 for PositivityTheory.ThKG.Loc.Bump.std_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:22:25.49601+00:00
-- url     : https://prove2.me/submissions/cd65b0bd-8c97-490a-817c-f93451425268

import Definitions.hex_29.hex_83.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_TracePiReal
import Definitions.hex_c4.hex_23.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_DictIrr
import Definitions.hex_1a.hex_39.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_TensOfEval
import Definitions.hex_3b.hex_22.Def_Development_WeilBound_ThetaLifts_LocalTheory_ArchimedeanBumps_ArchHeisOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9b.hex_c8.Thm_Formalism_L2_Col_CoefPk_finrank_pos
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKG PositivityTheory.ThKG.Loc PositivityTheory.ThKG.Loc.Bump
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open PositivityTheory.ThKG.Loc.Cone
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
open scoped Classical
variable {κ : Type} [Fintype κ]
namespace PositivityTheory.ThKG.Loc.Bump
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) : ψ ≠ 1 := by
  intro h
  have hd : (0 : ℝ) < Module.finrank ℝ (mixedEmbedding.mixedSpace F) := by
    rw [mixedEmbedding.finrank]; exact_mod_cast Module.finrank_pos
  set d : ℝ := ((Module.finrank ℝ (mixedEmbedding.mixedSpace F) : ℕ) : ℝ) with hd'
  have e0 : evI F (realAd F (2 * d)⁻¹) = algebraMap ℝ _ (2 * d)⁻¹ := RingEquiv.apply_symm_apply _ _
  have := hψ.2.2 (realAd F (2 * d)⁻¹) (fun s hs => Prod.ext (by
    change s.1 * _ = 0
    rw [evI_eq_zero.1 hs, zero_mul]) (mul_zero s.2))
  rw [h, e0, Algebra.trace_algebraMap, nsmul_eq_mul, ← hd', AddChar.one_apply] at this
  have e : -(2 * Real.pi * Complex.I) * ((d * (2 * d)⁻¹ : ℝ) : ℂ) = -(Real.pi * Complex.I) := by
    rw [show d * (2 * d)⁻¹ = 2⁻¹ by field_simp]; push_cast; ring
  rw [e, Complex.exp_neg, Complex.exp_pi_mul_I] at this
  norm_num at this
end PositivityTheory.ThKG.Loc.Bump
