-- Prove2me | solution 1 for Formalism.L2.Th1.E.TransW.opU_add_lattice
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:13:02.183758+00:00
-- url     : https://prove2.me/submissions/eac0d16e-32d8-4e1e-837e-14bab6e37c3b

import Definitions.hex_8f.hex_b6.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_StatementW
import Definitions.hex_a5.hex_99.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_VIntegral
import Definitions.hex_07.hex_16.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSysW
import Definitions.hex_a6.hex_dc.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_TransW
import Theorems.hex_da.hex_91.Thm_Formalism_ELL_FormalGroupPointsTorsion_key
import Theorems.hex_ed.hex_1e.Thm_Formalism_FG_FormalGroupCoefficients_key
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_08.hex_cd.Thm_Formalism_L2_Th1_A_IsDer_map_add
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul
import Theorems.hex_8b.hex_3b.Thm_Formalism_L2_Th1_A_IsDer_toDerivation_apply
import Theorems.hex_d6.hex_24.Thm_Formalism_L2_Th1_A_dLDR_apply
import Theorems.hex_34.hex_e9.Thm_Formalism_L2_Th1_A_dLD_apply
import Theorems.hex_94.hex_ac.Thm_Formalism_L2_Th1_B_Jets_key
import Theorems.hex_a5.hex_09.Thm_Formalism_L2_Th1_F_EndoZ_T_congr
import Theorems.hex_48.hex_e5.Thm_Formalism_L2_Th1_F_LegendreModelEllipticTorsion_key
import Theorems.hex_11.hex_db.Thm_Formalism_L2_Th1_F_sgStarQuasi
import Theorems.hex_86.hex_18.Thm_Formalism_LT_InvIntP_key
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.L2.Th1.A.IsDer.toDerivation_apply
attribute [local simp] Formalism.L2.Th1.A.dLDR_apply
attribute [local simp] Formalism.L2.Th1.A.dLD_apply



set_option autoImplicit false
open PowerSeries
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.E
open Formalism.L2.Th1.F (opU sgStar th0 taylor0)
open Formalism.L2.Th1.B (fExp)
open Formalism.L2.Th1.E.TransW
variable (l : ℕ) [Fact l.Prime] (L : PeriodPair) (ι : ℂ ≃+* ℂ_[l]) (W : WeierstrassCurve ℂ_[l])
variable {l L ι W}
variable (l L ι W)
namespace Formalism.L2.Th1.E.TransW
theorem _root_.solution (t ω : ℂ) (hω : ω ∈ L.lattice) :
    opU L (t + ω) (sgStar L) = fun z =>
      ((Complex.exp (-(Real.pi : ℂ) * Complex.I * (Formalism.L2.Th1.F.altE L t ω : ℂ)))⁻¹ *
        Formalism.L2.Th1.F.semiChar L ω) * opU L t (sgStar L) z := by
  funext z
  have hq := Formalism.L2.Th1.F.sgStarQuasi L ω (z + t) hω
  have hc : ((Formalism.L2.Th1.F.altE L t ω : ℝ) : ℂ) * Complex.I
      = (Formalism.L2.Th1.F.herm L t ω - (starRingEnd ℂ) (Formalism.L2.Th1.F.herm L t ω)) / 2 := by
    rw [Complex.sub_conj]
    unfold Formalism.L2.Th1.F.altE
    push_cast
    ring
  have hcj : (starRingEnd ℂ) (Formalism.L2.Th1.F.herm L t ω) = Formalism.L2.Th1.F.herm L ω t := by
    simp only [Formalism.L2.Th1.F.herm, map_div₀, map_mul, Complex.conj_conj, Complex.conj_ofReal]
    ring
  have key : Complex.exp ((Real.pi : ℂ) * Formalism.L2.Th1.F.herm L (z + t) ω
        + (Real.pi : ℂ) * Formalism.L2.Th1.F.herm L ω ω / 2)
      * Complex.exp (-(Real.pi : ℂ) * Formalism.L2.Th1.F.herm L z (t + ω)
        - (Real.pi : ℂ) * Formalism.L2.Th1.F.herm L (t + ω) (t + ω) / 2)
      = (Complex.exp (-(Real.pi : ℂ) * Complex.I * (Formalism.L2.Th1.F.altE L t ω : ℂ)))⁻¹
        * Complex.exp (-(Real.pi : ℂ) * Formalism.L2.Th1.F.herm L z t
          - (Real.pi : ℂ) * Formalism.L2.Th1.F.herm L t t / 2) := by
    rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    rw [show -(-(Real.pi : ℂ) * Complex.I * ((Formalism.L2.Th1.F.altE L t ω : ℝ) : ℂ))
        = (Real.pi : ℂ) * (((Formalism.L2.Th1.F.altE L t ω : ℝ) : ℂ) * Complex.I) by ring, hc, hcj]
    simp only [Formalism.L2.Th1.F.herm, map_add]
    ring
  simp only [opU]
  rw [show z + (t + ω) = z + t + ω by ring, hq]
  linear_combination (Formalism.L2.Th1.F.semiChar L ω * sgStar L (z + t)) * key
end Formalism.L2.Th1.E.TransW
