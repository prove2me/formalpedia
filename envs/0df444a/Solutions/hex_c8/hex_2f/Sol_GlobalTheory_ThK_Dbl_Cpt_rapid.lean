-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Cpt.rapid
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:23:12.112269+00:00
-- url     : https://prove2.me/submissions/2b399d1c-6e48-414d-a45a-c63cd71cf399

import Definitions.hex_c2.hex_bf.Def_Development_WeilBound_ThetaLifts_LatticeBasics_PairsStable
import Definitions.hex_5b.hex_d2.Def_Development_WeilBound_ThetaLifts_FrameEstimates_SquareIntegrableWeilRange
import Definitions.hex_06.hex_a7.Def_Development_WeilBound_ThetaLifts_CartanFactorisation_CartanConj
import Definitions.hex_62.hex_38.Def_Development_WeilBound_ThetaLifts_LatticeBasics_FdEqZero
import Theorems.hex_94.hex_6d.Thm_GlobalTheory_ThK_Dbl_Cpt_bdd
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E} {n : ℕ}
variable {J : Matrix (Fin n) (Fin n) E}
namespace GlobalTheory.ThK.Dbl
namespace Cpt
theorem _root_.solution {Y : Spc F E n} (h : Cpt σ Y.J) {f : UA σ Y.J → ℂ} (hc : Continuous f)
    (hi : ∀ γ ∈ ratU σ Y.J, ∀ g, f (γ * g) = f g) : IsRapid f := by
  obtain ⟨C, hC⟩ := h.bdd hc hi
  obtain ⟨b, hb⟩ := h.hgt
  exact ⟨hc, hi, fun N => ⟨C * (b : ℝ) ^ N, fun g => mul_le_mul (hC g) (pow_le_pow_left₀ (NNReal.coe_nonneg _) (hb g) N)
    (by positivity) ((norm_nonneg _).trans (hC g))⟩⟩
end Cpt
end GlobalTheory.ThK.Dbl
