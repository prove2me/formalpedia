-- Prove2me | solution 1 for GlobalTheory.EtC.acyclic_of_isTensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T21:40:19.835145+00:00
-- url     : https://prove2.me/submissions/bbdd1fdf-f211-40f5-8a1f-f8ef81dd1796

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_5c.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleLocalPropertyCalculusRules
import Definitions.hex_4b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleSheafShortComplexExactIffLocallyStatement
import Definitions.hex_f9.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorFlatEtaleSheafPreservesLocalExactnessStatement
import Definitions.hex_68.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AcyclicTensorAcyclicFlatEtaleComplex
import Theorems.hex_1c.hex_49.Thm_GlobalTheory_EtC_Pair_lift_tensD
import Theorems.hex_1f.hex_a9.Thm_GlobalTheory_EtC_Pair_lift_tensRes
import Theorems.hex_f4.hex_e7.Thm_GlobalTheory_EtC_Sec_res_map
import Theorems.hex_b0.hex_73.Thm_GlobalTheory_EtC_Tens_res_d
import Theorems.hex_c2.hex_2f.Thm_GlobalTheory_EtC_Tens_cycle_loc_boundary
import Theorems.hex_ce.hex_70.Thm_GlobalTheory_EtC_loc_calculus
import Theorems.hex_ff.hex_c5.Thm_GlobalTheory_T_etaleSheaf_shortComplex_exact_iff_locally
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
theorem _root_.solution : ∀ (R : Type) [CommRing R] {C J T : Cx R} (a b : ℤ) [C.IsStrictlyGE a] [J.IsStrictlyGE b]
    (τ : Pair C J T), τ.IsTensor → (∀ t, FlatS (J.X t)) → C.Acyclic → T.Acyclic := by
  intro R _ C J T a b _ _ τ hT hJ hC j
  obtain ⟨L_all, L_mono, -, -, L_trans, -, -⟩ := loc_calculus
  obtain ⟨w, rfl⟩ : ∃ w, j = w + 1 := ⟨j - 1, by ring⟩
  rw [T.exactAt_iff' w (w + 1) (w + 1 + 1) (by simp) (by simp), GlobalTheory.T.etaleSheaf_shortComplex_exact_iff_locally]
  rintro U (z : Sec (T.X (w + 1)) U) (hz' : Sec.map (T.d (w + 1) (w + 1 + 1)) z = 0)
  apply L_trans
  refine L_mono _ _ _ (hT.1 U (w + 1) z) ?_
  rintro V g ⟨x, hx⟩
  have h1 : τ.lift V (w + 1 + 1) (Tens.d C J V (w + 1) x) = 0 := by
    rw [Pair.lift_tensD, hx, ← Sec.res_map, hz']
    exact map_zero _
  apply L_trans
  refine L_mono _ _ _ (hT.2 V (w + 1 + 1) _ h1) ?_
  intro W k hk
  rw [Tens.res_d] at hk
  refine L_mono _ _ _ (Tens.cycle_loc_boundary a b hJ hC w W _ hk) ?_
  rintro W' m ⟨y, hy⟩
  refine ⟨τ.lift W' w y, ?_⟩
  change Sec.map (T.d w (w + 1)) (τ.lift W' w y) = _
  rw [← Pair.lift_tensD, hy, Pair.lift_tensRes, Pair.lift_tensRes, hx]
  simp [Sec.res, op_comp, Functor.map_comp]
  rfl
end GlobalTheory.EtC
