-- Prove2me | solution 1 for GlobalTheory.Glob.IntegralWittCoefficients.exists_ok_of_isModelU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T14:14:34.742101+00:00
-- url     : https://prove2.me/submissions/3ad119cb-1782-4151-8017-303503681c3c

import Mathlib
import Definitions.hex_19.hex_65.Def_Development_AbelianVarietyTheory_Definitions_Foundations_LatticeIntegralCoordinates
import Definitions.hex_37.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFixedOfContract
import Definitions.hex_20.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DatumCurveIntegralUnitDiscModel
import Definitions.hex_83.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDiscriminantTwelfthRootOfIdeal
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_82.hex_a6.Thm_GlobalTheory_GenusOneDatum_coeff_one_flog
import Theorems.hex_7e.hex_e9.Thm_GlobalTheory_GenusOneDatum_constantCoeff_flog
import Theorems.hex_37.hex_37.Thm_GlobalTheory_GenusOneDatum_exists_isWq
import Theorems.hex_f7.hex_d0.Thm_GlobalTheory_GenusOneDatum_exists_subst_eq_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric
open GlobalTheory GlobalTheory.Glob GlobalTheory.Glob.IntegralWittCoefficients
namespace GlobalTheory.Glob.IntegralWittCoefficients
theorem _root_.solution (p : ℕ) [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) (Λ : AddSubgroup ℂ)
    (C : WeierstrassCurve.VariableChange ℂ_[p]) (hC : IsModelU lam Λ C) :
    ∃ wq ex : PowerSeries ℂ_[p], (⟨lam, Λ, C, wq, ex⟩ : G1 p).Ok := by
  obtain ⟨wq, hwq⟩ := GlobalTheory.GenusOneDatum.exists_isWq (C • wModel lam Λ)
  obtain ⟨ex, he0, he⟩ := GlobalTheory.GenusOneDatum.exists_subst_eq_X _
    (GlobalTheory.GenusOneDatum.constantCoeff_flog _ wq) (GlobalTheory.GenusOneDatum.coeff_one_flog hwq)
  exact ⟨wq, ex, hC, hwq, he0, he⟩
end GlobalTheory.Glob.IntegralWittCoefficients
