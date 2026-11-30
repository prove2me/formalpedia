-- Prove2me | solution 1 for GlobalTheory.EtC.Tens.d_upper_edge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:35:14.068083+00:00
-- url     : https://prove2.me/submissions/f315cdf4-9d20-4fd2-ac93-c6510d6b4b55

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_f9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatEtaleSheafPreservesLocalExactnessStatement
import Definitions.hex_68.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicTensorAcyclicFlatEtaleComplex
import Theorems.hex_73.hex_6a.Thm_GlobalTheory_EtC_Tens_d_of
import Theorems.hex_7f.hex_8b.Thm_GlobalTheory_EtC_Tens_upper_of
import Theorems.hex_3f.hex_ee.Thm_GlobalTheory_EtC_Tens_upper_add
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open scoped DirectSum TensorProduct
open GlobalTheory GlobalTheory.EtC
variable {R : Type} [CommRing R]
open scoped DirectSum TensorProduct
namespace GlobalTheory.EtC
namespace Tens
theorem _root_.solution (I J : Cx R) (U : Scheme.{0}) (w n s : ℤ) (h : s + n = w) (x : Tens I J U w) :
    Tens.d I J U w (Tens.upper n x) ⟨(s + 1, n), by simp only; omega⟩ =
      TensorProduct.map (Sec.lin (I.d s (s + 1)) U) LinearMap.id (x ⟨(s, n), h⟩) := by
  induction x using DirectSum.induction_on with
  | zero => simp [Tens.upper]
  | of p y =>
    obtain ⟨⟨a, b⟩, hp⟩ := p
    rw [Tens.upper_of]
    by_cases hab : a = s ∧ b = n
    · obtain ⟨rfl, rfl⟩ := hab
      rw [if_pos le_rfl, Tens.d_of, DFinsupp.add_apply, DFinsupp.smul_apply, DirectSum.of_eq_same, DirectSum.of_eq_of_ne,
        smul_zero, add_zero, DirectSum.of_eq_same]
      intro e; simp at e
    · rw [DirectSum.of_eq_of_ne]
      · split_ifs with hb
        · rw [Tens.d_of, DFinsupp.add_apply, DFinsupp.smul_apply, DirectSum.of_eq_of_ne, DirectSum.of_eq_of_ne,
            smul_zero, add_zero, map_zero]
          · intro e; simp at e; simp at hb; omega
          · intro e; simp at e; simp at hb hp; omega
        · simp
      · intro e; simp at e; omega
  | add x y hx hy => rw [Tens.upper_add, map_add, DFinsupp.add_apply, hx, hy, DFinsupp.add_apply, map_add]
end Tens
end GlobalTheory.EtC
