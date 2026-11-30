-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.CuspGeom.nonempty_of_wittIndex
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:02.651026+00:00
-- url     : https://prove2.me/submissions/0dab7c29-e4a0-4991-9006-b348091efc58

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_bd.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaWeightHeightConstants
import Definitions.hex_10.hex_c3.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TotallyPositiveExponents
import Definitions.hex_d3.hex_61.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CuspFormNormData
import Theorems.hex_57.hex_a0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ThetaWeightHeightConstants_wittIndexOf_isGreatest


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree
open Formalism.BasicNotions NumberField IsDedekindDomain
open GlobalTheory.IndefiniteRowSideFullHecke.ThetaWeightHeightConstants GlobalTheory.IndefiniteRowSideFullHecke.TotallyPositiveExponents
open scoped TensorProduct ComplexOrder
open GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.CuspGeom
variable {D : D7} {j : Lift D.R} (c : CuspGeom D j)
namespace GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.CuspGeom
theorem _root_.solution (h : wittIndex D j = rho j) : Nonempty (CuspGeom D j) := by
  letI := D.host.cmStar
  obtain ⟨U, hU, hd⟩ := (wittIndexOf_isGreatest (Wsp D j)).1
  have hr : Module.finrank D.host.E U = rho j := hd.trans h
  let b : Module.Basis (Fin (rho j)) D.host.E U := Module.finBasisOfFinrankEq _ _ hr
  exact ⟨{ lat := (Wsp D j).L0
           lat_lat := (Wsp D j).standardTuple_isLattice
           lat_unimod := (Wsp D j).baseLattice_isUnimodular
           frame := U.subtype ∘ₗ b.equivFun.symm.toLinearMap
           frame_inj := U.subtype_injective.comp b.equivFun.symm.injective
           frame_iso := fun u u' => hU _ (b.equivFun.symm u).2 _ (b.equivFun.symm u').2 }⟩
end GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.CuspGeom
