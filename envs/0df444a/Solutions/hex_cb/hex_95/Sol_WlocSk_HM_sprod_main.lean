-- Prove2me | solution 1 for WlocSk.HM.sprod_main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:22:38.386936+00:00
-- url     : https://prove2.me/submissions/84a1a5aa-c36f-4ef8-bdd7-a5b285f53bf1

import Definitions.hex_09.hex_fd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_HaarWN
import Definitions.hex_76.hex_f5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_SubgroupHypothesisHolds
import Definitions.hex_9b.hex_70.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LocalWeightCharts_ProductDecompositionHolds
import Theorems.hex_d9.hex_17.Thm_WlocSk_HM_s_clsub
import Theorems.hex_e9.hex_8b.Thm_WlocSk_HM_prod_haar
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_6e.hex_39.Thm_Formalism_L2_SG_Pf_admitted_c1
import Theorems.hex_45.hex_42.Thm_Formalism_L2_SG_Pf_admitted_c2
import Theorems.hex_61.hex_46.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_prod
import Theorems.hex_a2.hex_bf.Thm_WlocSk_HM_haar_unique


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Topology
open scoped ENNReal NNReal Pointwise
open WlocSk WlocSk.HM
open Formalism.QuantumDeterminants Formalism.MainNotions.S
variable {k r : ℕ}
namespace WlocSk.HM
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) (hz : inWb k r z) (hT : 0 < Tz k r z)
    (hconj : ∀ h ∈ UWset k r z, ∀ m ∈ Nset k r, h⁻¹ * m * h ∈ Nset k r)
    (μW μN μS : Measure (Mt k r)) (hW : IsHaarOn (UWset k r z) μW) (hN : IsHaarOn (Nset k r) μN)
    [IsFiniteMeasure μW] (hNc : ∀ K : Set (Mt k r), IsCompact K → μN K < ⊤) (hS : IsHaarOn (Sset k r z) μS) :
    ∃ cS : ℝ≥0∞, cS ≠ 0 ∧ cS ≠ ⊤ ∧ (μW.prod μN).map mulP = cS • μS := by
  have hSc := s_clsub z hz hT hconj
  obtain ⟨c1, h10, h1t, e1⟩ := haar_unique _ hSc _ (prod_haar z hz hT hconj μW μN hW hN hNc)
  obtain ⟨c2, h20, h2t, e2⟩ := haar_unique _ hSc _ hS
  refine ⟨c1 / c2, (ENNReal.div_pos_iff.mpr ⟨h10, h2t⟩).ne', ENNReal.div_ne_top h1t h20, ?_⟩
  rw [e1, e2, smul_smul, ENNReal.div_mul_cancel h20 h2t]
end WlocSk.HM
