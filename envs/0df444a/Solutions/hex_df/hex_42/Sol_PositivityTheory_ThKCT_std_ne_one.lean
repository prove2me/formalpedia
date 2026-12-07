-- Prove2me | solution 1 for PositivityTheory.ThKCT.std_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:03.088649+00:00
-- url     : https://prove2.me/submissions/d36aa309-8cc0-458a-b86b-81da8ce090f1

import Definitions.hex_82.hex_5b.Def_Development_WeilBound_ThetaLifts_SmallCones_ThetaUniq
import Definitions.hex_4f.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_AdelicCharacterRationalDual
import Definitions.hex_f0.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_HeisenbergCommutingOperatorScalar
import Definitions.hex_9c.hex_64.Def_Development_WeilBound_ThetaLifts_SmallCones_FourierUniq
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.ThKCT
open scoped Matrix
open NumberField Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
variable {F : Type} [Field F] [NumberField F]
namespace PositivityTheory.ThKCT
theorem _root_.solution {ψ : AddChar (AF F) ℂ} (h : IsStd ψ) : ψ ≠ 1 := by
  intro h1
  have hn : 0 < Module.finrank ℚ F := Module.finrank_pos
  let m : NumberField.mixedEmbedding.mixedSpace F :=
    algebraMap ℝ (NumberField.mixedEmbedding.mixedSpace F) (1 / (2 * (Module.finrank ℚ F : ℝ)))
  let a : AF F := ((NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).symm m, 0)
  have hAt : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.At (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F) a := by
    intro u hu
    have hu1 : u.1 = 0 := by
      have h2 : NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F u.1 = 0 := hu
      exact (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).injective (h2.trans (map_zero _).symm)
    show u * a = 0
    exact Prod.ext (by show u.1 * _ = 0; rw [hu1, zero_mul]) (by show u.2 * 0 = 0; rw [mul_zero])
  have hψa := h.2.2 a hAt
  rw [h1, AddChar.one_apply] at hψa
  have htr : Algebra.trace ℝ (NumberField.mixedEmbedding.mixedSpace F) (GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.evI F a) = 1 / 2 := by
    show Algebra.trace ℝ _ (NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F
      ((NumberField.InfiniteAdeleRing.ringEquiv_mixedSpace F).symm m)) = 1 / 2
    rw [RingEquiv.apply_symm_apply, Algebra.trace_algebraMap, NumberField.mixedEmbedding.finrank, nsmul_eq_mul]
    have : (Module.finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  rw [htr] at hψa
  have he : Complex.exp (-(2 * ↑Real.pi * Complex.I) * (((1 / 2 : ℝ)) : ℂ)) = -1 := by
    rw [show -(2 * ↑Real.pi * Complex.I) * (((1 / 2 : ℝ)) : ℂ) = -(↑Real.pi * Complex.I) by push_cast; ring]
    rw [Complex.exp_neg, Complex.exp_pi_mul_I]
    norm_num
  rw [he] at hψa
  norm_num at hψa
end PositivityTheory.ThKCT
