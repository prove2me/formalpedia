-- Prove2me | solution 1 for GlobalTheory.DRFil.graded_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T10:13:21.18431+00:00
-- url     : https://prove2.me/submissions/eecd391a-700a-4553-b156-5492c521b3a3

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_fb.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CLTateInvariantsFiniteExtensionMem
import Definitions.hex_9e.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfTateTwistInvariantFiniteExtension
import Definitions.hex_07.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonemptyThetaDeRhamFilZeroConcretePeriod
import Definitions.hex_38.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFinExt
import Definitions.hex_66.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamDieudonneSpansTensorDeRhamPeriodsStatement
import Definitions.hex_05.hex_61.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DeRhamComparisonIsFiltered
import Theorems.hex_f1.hex_d4.Thm_GlobalTheory_DRFil_fil_iff
import Theorems.hex_6b.hex_e2.Thm_GlobalTheory_DRFil_isUnit_cyclotomicPeriod_deRham
import Theorems.hex_d4.hex_d8.Thm_GlobalTheory_DRFil_fil_shift
import Theorems.hex_5e.hex_79.Thm_GlobalTheory_DRFil_theta_sub_iff
import Theorems.hex_e6.hex_74.Thm_GlobalTheory_DRFil_theta_mul
import Theorems.hex_42.hex_68.Thm_GlobalTheory_DRFil_theta_zero
import Theorems.hex_bb.hex_77.Thm_Reformulated_AutPerF_Bcris_isUnit_cyclotomicPeriod_deRham


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per
open GlobalTheory GlobalTheory.DRFil
variable {l : ℕ} [Fact l.Prime] {P : LocPrime l} {AI : LocAinf l P}
namespace GlobalTheory.DRFil
theorem _root_.solution (Θ : MainNotions.LocalSituation.ThetaL P AI) (K : FinExt l) (a : ℤ) (b : P.R.BdR)
    (hb : b ∈ (P.PD K).Fil a) (hn : b ∉ (P.PD K).Fil (a + 1)) :
    ∃ β ∈ (P.PD K).Fil (-a), β * b - 1 ∈ (P.PD K).Fil 1 := by
  obtain ⟨T, hT⟩ := isUnit_cyclotomicPeriod_deRham (P := P) K
  rw [fil_shift Θ K T hT (-a)] at hb hn
  rw [add_neg_cancel] at hb
  rw [show a + 1 + -a = 1 by ring, ← sub_zero (_ * b), theta_sub_iff Θ K hb (Submodule.zero_mem _),
    theta_zero] at hn
  obtain ⟨u, hu, e⟩ := Θ.θ_onto (Θ.θ (((T ^ (-a) : P.R.BdRˣ) : P.R.BdR) * b))⁻¹
  rw [fil_iff _ K] at hu
  refine ⟨((T ^ (-a) : P.R.BdRˣ) : P.R.BdR) * u, ?_, ?_⟩
  · have := (fil_shift Θ K T hT (-a) 0 u).1 hu
    rwa [zero_add] at this
  · have h0 := (P.PD K).Fil_mul _ _ _ _ hu hb
    rw [add_zero] at h0
    rw [mul_comm _ u, mul_assoc, theta_sub_iff Θ K h0 (P.PD K).one_mem, theta_mul Θ K hu hb, e,
      Θ.θ_one, inv_mul_cancel₀ hn]
end GlobalTheory.DRFil
