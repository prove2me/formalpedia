-- Prove2me | Theorems.hex_33.hex_89.Thm_GlobalTheory_EtC_Tens_d_of_tmul
-- name    : GlobalTheory.EtC.Tens.d_of_tmul
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T21:30:11.36606+00:00
-- url     : https://prove2.me/theorems/3389c9fa-0e0e-5f8a-9695-eefee7157b21
-- title:
--   Tens: d of tmul
-- statement:
--   The Tens construction uses the d of tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AcyclicTensorAcyclicFlatEtaleComplex.lean#L31-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AcyclicTensorAcyclicFlatEtaleComplex.lean#L31-L38

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_f9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatEtaleSheafPreservesLocalExactnessStatement
import Definitions.hex_68.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicTensorAcyclicFlatEtaleComplex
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

theorem GlobalTheory.EtC.Tens.d_of_tmul (I J : Cx R) (U : Scheme.{0}) (w : ℤ) (p : {p : ℤ × ℤ // p.1 + p.2 = w})
    (a : Sec (I.X p.1.1) U) (b : Sec (J.X p.1.2) U) :
    Tens.d I J U w (Tens.of I J U w p (a ⊗ₜ b)) =
      Tens.of I J U (w + 1) ⟨(p.1.1 + 1, p.1.2), by have := p.2; simp only at this ⊢; omega⟩
          (Sec.map (I.d p.1.1 (p.1.1 + 1)) a ⊗ₜ b) +
        ((p.1.1.negOnePow : ℤˣ) : ℤ) • Tens.of I J U (w + 1) ⟨(p.1.1, p.1.2 + 1), by have := p.2; simp only at this ⊢; omega⟩
          (a ⊗ₜ Sec.map (J.d p.1.2 (p.1.2 + 1)) b) := by sorry
