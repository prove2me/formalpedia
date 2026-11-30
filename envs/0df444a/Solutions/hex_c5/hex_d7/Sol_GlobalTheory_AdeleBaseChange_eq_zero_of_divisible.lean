-- Prove2me | solution 1 for GlobalTheory.AdeleBaseChange.eq_zero_of_divisible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T06:26:59.46273+00:00
-- url     : https://prove2.me/submissions/7aea57e5-21ec-4525-8a3a-e0865e68635c

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_18.hex_18.Def_Formalism_LocalToGlobal_Divisibility_Tuples
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_e3.hex_f1.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_AfsplitB
import Definitions.hex_d3.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FiniteAdeleStrongApproximationModNat
import Definitions.hex_eb.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_IntegralFiniteAdeleCompleteSeparated
import Definitions.hex_42.hex_22.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_HeightOneSpectrumPlacesOverFiniteSet
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Theorems.hex_45.hex_74.Thm_GlobalTheory_AdeleBaseChange_sum_coord
import Theorems.hex_65.hex_69.Thm_GlobalTheory_AdeleBaseChange_exists_coord_denom
import Theorems.hex_be.hex_cc.Thm_GlobalTheory_AdeleBaseChange_eq_zero_of_nsmul_eq_zero
import Theorems.hex_8e.hex_ac.Thm_GlobalTheory_AdLat_integral_finiteAdele_complete_separated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.L2.DIV Formalism.UG Formalism.UG.P
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace GlobalTheory.AdeleBaseChange
theorem _root_.solution (y : AfE F E)
    (h : ∀ N : ℕ, 0 < N → ∃ w ∈ RInt F E, y = N • w) : y = 0 := by
  obtain ⟨D, hD, hc⟩ := exists_coord_denom F E
  rw [← sum_coord y]
  refine Finset.sum_eq_zero fun i _ => ?_
  have : D • coord i y = 0 := by
    refine (GlobalTheory.AdLat.integral_finiteAdele_complete_separated F).1 _ fun N hN => ?_
    obtain ⟨w, hw, rfl⟩ := h N hN
    exact ⟨_, hc w hw i, by rw [map_nsmul, smul_comm]⟩
  rw [eq_zero_of_nsmul_eq_zero (K := F) hD this, TensorProduct.tmul_zero]
end GlobalTheory.AdeleBaseChange
