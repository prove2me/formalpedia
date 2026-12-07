-- Prove2me | solution 2 for GlobalTheory.HWL.InvCont.pinned
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:51:13.062212+00:00
-- url     : https://prove2.me/submissions/719b5340-581f-44ba-9f4d-f9cd7435f296

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_d9.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ConvZero
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_1b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AlgHomExtOfConstantCoeffZero
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDiscStatement
import Definitions.hex_f8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIntegralCyclotomicChar
import Definitions.hex_1e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormCoeAlgebraMap
import Definitions.hex_22.hex_90.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasisConvergingOpenDisc
import Theorems.hex_2b.hex_47.Thm_P2M_GlobalTheory_HWL_InvCont_let__pow_f85fa3ccf3cc
import Theorems.hex_65.hex_f9.Thm_GlobalTheory_HWL_InvCont_exists_char
import Theorems.hex_12.hex_b7.Thm_GlobalTheory_Cyc_act_unique
import Theorems.hex_67.hex_31.Thm_GlobalTheory_Per_integers_completeDVR


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.HWL GlobalTheory.HWL.InvCont
variable {l : ℕ} [Fact l.Prime] {LL : FinExt l}
variable {P : LocPrime l} {K : FinExt l} {s : ℕ} {Γ : GamS P K s LL}
set_option maxHeartbeats 1000000
namespace GlobalTheory.HWL.InvCont
theorem _root_.solution (R : WSer Γ) : ∃ c : Γ.Gam → ℤ_[l]ˣ, ‖(c Γ.gam : ℤ_[l]) - 1‖ = (l : ℝ) ^ (-(s : ℤ)) ∧
    R.φ₀ = phi l _ ∧ (∀ g, R.γ₀ g = act l _ (c g)) ∧ ∀ k, R.Q k = QQ l ↥(OL LL) s := by
  obtain ⟨c, hu, hc⟩ := exists_char Γ
  obtain ⟨_, hO, hl0, hl1, -⟩ := GlobalTheory.Per.integers_completeDVR l LL
  have hq : X * R.q₀ = (1 + X) ^ l - 1 := by rw [R.q₀_def, P.PD_p]
  have hpin := fun g => act_unique l ↥(OL LL) hl0 hl1 (R.γ₀ g) R.φ₀ (c g) (R.φ₀_X.trans hq) (R.γ₀_comm g)
    (R.γ₀_X g).1 ((R.γ₀_X g).2.trans (hc g))
  refine ⟨c, hu, (hpin 1).1, fun g => (hpin g).2, fun k => ?_⟩
  rw [WSer.Q, letφ_pow _ _ _ hq R.φ₀_X, QQ, XX, add_sub_cancel]
end GlobalTheory.HWL.InvCont
