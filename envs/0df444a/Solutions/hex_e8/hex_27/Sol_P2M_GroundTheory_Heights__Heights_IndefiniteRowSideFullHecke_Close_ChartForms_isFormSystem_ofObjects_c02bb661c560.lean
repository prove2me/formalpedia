-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ChartForms_isFormSystem_ofObjects_c02bb661c560
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:40:45.897895+00:00
-- url     : https://prove2.me/submissions/2f1101d0-513b-4044-81c2-ac8d196ace5e

import Mathlib
import Definitions.hex_22.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Objects
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Theorems.hex_e2.hex_13.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_funFieldEquiv_mkF_11dd0b252176


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
open MvPolynomial
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {P : ArithVariety n}
open _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.ChartForms
variable {D : _root_.GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.AddBlockData P}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.ChartForms
theorem _root_.solution {D : Heights.AddBlockData P} (G : ChartForms (ofObjects D)) :
    D.IsFormSystem G.d G.g where
  pos := G.d_pos
  nonneg := G.dn_nonneg
  homog c j := G.isFormSystem.homog c j
  value c hc j := by
    apply (funFieldEquiv P).injective
    rw [map_mul, funFieldEquiv_mkF, funFieldEquiv_mkF]
    exact G.g_val c hc j
  dead c hc j := G.g_dead c hc j
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.ChartForms
