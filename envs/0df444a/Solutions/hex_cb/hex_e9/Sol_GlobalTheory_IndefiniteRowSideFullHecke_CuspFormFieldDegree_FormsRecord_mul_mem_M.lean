-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.FormsRecord.mul_mem_M
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:07:07.835144+00:00
-- url     : https://prove2.me/submissions/2c02e6d6-72c9-461d-9f0c-6bab360a1c1c

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_60.hex_bb.Def_Formalism_LocalRingCardinality_DataArith
import Definitions.hex_ca.hex_55.Def_Formalism_LocalRingCardinality_SpanPowerMembership_Places
import Definitions.hex_bd.hex_c9.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_ThetaWeightHeightConstants
import Definitions.hex_10.hex_c3.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_TotallyPositiveExponents
import Definitions.hex_d3.hex_61.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_CuspFormNormData
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul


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
attribute [instance] FormsRecord.acg FormsRecord.modK FormsRecord.fd FormsRecord.coefAcg FormsRecord.coefMod
open GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.FormsRecord
variable {D : D7} (Φ : FormsRecord D) {j : Lift D.R}
namespace GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.FormsRecord
theorem _root_.solution {G G' : ThetaWeight D j} {f : Φ.Cusp j G} {g : Φ.Cusp j G'} (hf : f ∈ Φ.M G)
    (hg : g ∈ Φ.M G') : Φ.mul f g ∈ Φ.M (G.add G') := fun y hy => by
  rw [Φ.vAt_mul]; exact add_nonneg (hf y hy) (hg y hy)
end GlobalTheory.IndefiniteRowSideFullHecke.CuspFormFieldDegree.FormsRecord
