-- Prove2me | solution 1 for GlobalTheory.LocElem.elem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T02:54:12.465621+00:00
-- url     : https://prove2.me/submissions/9ed34f6f-e2a8-4ea0-8222-a6260e6950c9

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_a4.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationLtOneIff
import Definitions.hex_9e.hex_df.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PadicIntegersFiniteExtGoodCoefficientRing
import Definitions.hex_d2.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalCohomologySevenElementaryFacts
import Theorems.hex_09.hex_ae.Thm_GlobalTheory_LocElem_padicInt_coeff
import Theorems.hex_b3.hex_e1.Thm_GlobalTheory_LocElem_mulSub_open
import Theorems.hex_cb.hex_10.Thm_GlobalTheory_LocElem_contAction_quotient
import Theorems.hex_1e.hex_95.Thm_GlobalTheory_LocElem_pr_eq_zero_of_coboundary
import Theorems.hex_d5.hex_ae.Thm_GlobalTheory_LocElem_quotShape_of_equiv
import Theorems.hex_ac.hex_cd.Thm_GlobalTheory_LocElem_mem_integers_iff_norm_le_one
import Theorems.hex_e8.hex_17.Thm_GlobalTheory_LocElem_isOpen_integers
import Theorems.hex_94.hex_13.Thm_GlobalTheory_LocalIntegers_isOpen_integers
import Theorems.hex_05.hex_96.Thm_ReciprocityTheory_ChartRestriction_T2_contAction_quotient
import Theorems.hex_24.hex_bf.Thm_ReciprocityTheory_ChartRestriction_T2_quotShape_of_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.NG Formalism.RepresentationBoundsCohomology.LOC Formalism.RepresentationBoundsCohomology.JT NumberField IsDedekindDomain ReciprocityTheory.Gal ReciprocityTheory.ChartRestriction.T2
open GlobalTheory GlobalTheory.LocElem
namespace GlobalTheory.LocElem
theorem _root_.solution : ReciprocityTheory.ChartRestriction.T2.Elem where
  padicInt := padicInt_coeff
  mulSub := @fun _ _ _ _ _ _ _ _ _ _ _ hM hO _ ha => mulSub_open hM hO ha
  contQuot := fun h T hT => contAction_quotient h T hT
  swapCob := fun D x t c hc hcz => pr_eq_zero_of_coboundary D x t c hc hcz
  shapeEquiv := fun Hc F Hc' F' d e h => quotShape_of_equiv Hc F Hc' F' d e h
  memOL := fun LL x => mem_integers_iff_norm_le_one LL x
  openOL := fun LL => isOpen_integers LL
end GlobalTheory.LocElem
