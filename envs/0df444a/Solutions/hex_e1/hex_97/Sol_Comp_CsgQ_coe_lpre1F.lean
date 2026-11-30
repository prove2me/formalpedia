-- Prove2me | solution 1 for Comp.CsgQ.coe_lpre1F
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-22T23:30:24.576799+00:00
-- url     : https://prove2.me/submissions/351e4e35-8f7d-449f-b82e-545e8c25d37e

import Definitions.hex_88.hex_41.Def_Comp_QualitativeLimitFinset
import Definitions.hex_3a.hex_24.Def_Comp_QualitativeLimitReach
import Theorems.hex_34.hex_9d.Thm_Comp_CsgQ_mem_lpre1F
import Theorems.hex_ae.hex_84.Thm_Comp_CsgQ_castIcc_coe
import Theorems.hex_c0.hex_14.Thm_Comp_CsgQ_coe_bF
import Theorems.hex_20.hex_65.Thm_Comp_CsgQ_coe_supportF
import Theorems.hex_d0.hex_dc.Thm_Comp_CsgQ_mem_aF
import Theorems.hex_27.hex_89.Thm_Comp_CsgQ_mem_bF
import Theorems.hex_a3.hex_ee.Thm_Comp_CsgQ_mem_gStepF
import Theorems.hex_c5.hex_c8.Thm_Comp_CsgQ_mem_pre1F
import Theorems.hex_a8.hex_be.Thm_Comp_CsgQ_mem_supportF
import Theorems.hex_06.hex_df.Thm_Comp_MatrixGameQ_toMatrixGame_A
attribute [local simp] Comp.CsgQ.castIcc_coe
attribute [local simp] Comp.CsgQ.coe_supportF
attribute [local simp] Comp.CsgQ.mem_aF
attribute [local simp] Comp.CsgQ.mem_bF
attribute [local simp] Comp.CsgQ.mem_gStepF
attribute [local simp] Comp.CsgQ.mem_pre1F
attribute [local simp] Comp.CsgQ.mem_supportF
attribute [local simp] Comp.MatrixGameQ.toMatrixGame_A


attribute [local simp] Comp.CsgQ.mem_lpre1F

set_option autoImplicit true
open Comp
open Csg
open Comp.CsgQ
variable {S A1 A2 : Type*} [Fintype S] [Fintype A1] [Fintype A2] [Nonempty A1] [Nonempty A2]
  [DecidableEq S] [DecidableEq A1] [DecidableEq A2]
namespace Comp.CsgQ
theorem _root_.solution (G : CsgQ S A1 A2) (h : G.WellFormed) (w : S → Finset A1) (x y : Finset S)
    (hw : ∀ s, (G.toCSG h).LW ↑x ↑y s = (↑(w s) : Set A1)) :
    (↑(G.lpre1F w x) : Set S) = (G.toCSG h).Lpre1 ↑x ↑y := by
  ext s
  simp only [Finset.mem_coe, mem_lpre1F, CSG.Lpre1, Set.mem_setOf_eq, hw s, ← coe_bF G h,
    Finset.coe_eq_univ]
end Comp.CsgQ
