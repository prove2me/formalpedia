-- Prove2me | solution 1 for P2M_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_group_acts_freely_classes__895a7ad09e79
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T05:33:50.671066+00:00
-- url     : https://prove2.me/submissions/cdb6cd17-14f6-40aa-bb0a-e8933e2d1a60

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_f5.hex_f9.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_CharacterFiniteLevelZeroOfForms
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_59.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_GroupActionMulSingleEqDilation
import Definitions.hex_e9.hex_ef.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_DiagonalSlopes_SlopeRamifiedInducedPrimeField
import Theorems.hex_67.hex_41.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_group_action_eq_unit_action
import Theorems.hex_a8.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_S0_group_acts_freely_classes
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col NumberField Module
variable {D : D7} {u : D.what₂.Word}
open Classical Formalism.L2.Forms
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
theorem _root_.solution (Tf : Forms0 D u) (hS : Formalism.MainNotions.product_first_zeroth_parts.admS D u) (hE : DiamondElementsExist Tf) (g : ∀ v, t2sG D u v)
    (c : (D.mem u).C.cls 0) (h : t2sAc Tf hE g c = c) : g = 1 := by
  haveI : Fact (D.mem u).A.T.Prime := ⟨(D.mem u).A.T_prime⟩
  have h1 : t2xAc Tf hE (t2sPc g) c = c := by
    rw [← group_action_eq_unit_action Tf hE g c]
    exact h
  have h2 := group_acts_freely_classes Tf hS hE (t2sPc g) c h1
  exact (t2sPc (D := D) (u := u)).injective (h2.trans (map_one _).symm)
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.S0
