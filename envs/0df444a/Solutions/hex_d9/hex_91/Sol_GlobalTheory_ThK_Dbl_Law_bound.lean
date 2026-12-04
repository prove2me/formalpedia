-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Law.bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:35:53.843869+00:00
-- url     : https://prove2.me/submissions/7959684a-cef8-43a8-a5ae-4490ebeaaa80

import Definitions.hex_88.hex_20.Def_Development_WeilBound_ThetaLifts_LatticeBasics_Unfold0
import Definitions.hex_4d.hex_de.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FarRight
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Definitions.hex_d4.hex_b7.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ContinuousFlat
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open GlobalTheory.Doubling (absE)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ} {Y : Spc F E n}
  {K : Subgroup (G2 σ Y)} {a : G2 σ Y → ℝ} {χ : Chr F E} {z s₀ : ℂ} {f : G2 σ Y → ℂ} {e : UA σ Y.J × UA σ Y.J →* G2 σ Y}
namespace GlobalTheory.ThK.Dbl
namespace Law
theorem _root_.solution (hf : Law χ z f) (hc : Continuous f) (h : IsHgt K a) (hK : IsCompact (K : Set (G2 σ Y))) :
    ∃ C : ℝ, ∀ x, ‖f x‖ ≤ C * a x ^ z.re := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨C, fun x => ?_⟩
  obtain ⟨p, t, hp, k, hk, rfl⟩ := h.iwa x
  rw [hf p t k hp, h.val p t hp k hk, norm_mul, norm_mul, Circle.norm_coe, one_mul, Complex.norm_cpow_eq_rpow_re_of_pos (absE_pos _),
    mul_comm]
  exact mul_le_mul_of_nonneg_right (hC k hk) (Real.rpow_nonneg (absE_pos _).le _)
end Law
end GlobalTheory.ThK.Dbl
