-- Prove2me | solution 1 for GroundTheory.PAdicHodge.TeichLift.gcdStates_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T06:51:24.761907+00:00
-- url     : https://prove2.me/submissions/5858b129-d5b2-4a48-8e02-8593349fe86f

import Mathlib
import Definitions.hex_72.hex_a3.Def_GroundTheory_PAdicHodge_CauchySeqOfIncrements
import Definitions.hex_62.hex_bd.Def_GroundTheory_PAdicHodge_ToUntiltFieldEqZeroIff
import Theorems.hex_0a.hex_10.Thm_GroundTheory_PAdicHodge_TeichLift_gcdStep_spec
import Theorems.hex_62.hex_ab.Thm_GroundTheory_PAdicHodge_Robba_coeff_single
import Theorems.hex_c4.hex_28.Thm_GroundTheory_PAdicHodge_Robba_single_zero_one
import Theorems.hex_cb.hex_b1.Thm_GroundTheory_PAdicHodge_TeichLift_coe_ptElt
import Theorems.hex_f1.hex_68.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_ofCoeff
import Theorems.hex_cc.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_coeff_zero_elem
import Theorems.hex_49.hex_81.Thm_GroundTheory_PAdicHodge_TeichLift_ptProd_append
import Theorems.hex_8a.hex_9e.Thm_P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.PAdicHodge.Robba.coeff_single
attribute [local simp] GroundTheory.PAdicHodge.Robba.single_zero_one
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coe_ptElt
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_ofCoeff
attribute [local simp] GroundTheory.PAdicHodge.TeichLift.coeff_zero_elem
attribute [local simp] P2M_GroundTheory_PAdicHodge_TeichLift_coeff___mul_zero_c24e500c7aa0



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.PAdicHodge
open GroundTheory.PAdicHodge.TeichLift
open Laurent Filter Topology UniformSpace
variable {p : ℕ} [hp : Fact p.Prime] {L : Type*} [NontriviallyNormedField L] [IsUltrametricDist L]
  [CharP L p] [PerfectRing L p] {Γ : Type*} [CommRing Γ] (T : TeichLift p L Γ)
  {ρ0 : Set.Ioo (0 : ℝ) 1} [CompleteSpace L]
variable (hRE : T.RootExists)
include hRE
namespace GroundTheory.PAdicHodge.TeichLift
theorem _root_.solution (S0 : T.GcdSt ρ0) (k : ℕ) :
    S0.x = T.ptProd ρ0 ((List.range k).flatMap (T.gcdRemoved hRE S0)) * (T.gcdStates hRE S0 k).x ∧
      S0.y = T.ptProd ρ0 ((List.range k).flatMap (T.gcdRemoved hRE S0)) *
        (T.gcdStates hRE S0 k).y := by
  induction k with
  | zero => simp [gcdStates, ptProd]
  | succ k ih =>
    obtain ⟨hx, hy, -, -⟩ := T.gcdStep_spec hRE k (T.gcdStates hRE S0 k)
    rw [List.range_succ, List.flatMap_append, ptProd_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    refine ⟨?_, ?_⟩
    · rw [ih.1, hx, mul_assoc]; rfl
    · rw [ih.2, hy, mul_assoc]; rfl
end GroundTheory.PAdicHodge.TeichLift
