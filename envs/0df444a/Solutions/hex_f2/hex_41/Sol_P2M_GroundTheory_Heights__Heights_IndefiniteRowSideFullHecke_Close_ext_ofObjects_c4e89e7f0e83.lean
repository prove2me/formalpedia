-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ext_ofObjects_c4e89e7f0e83
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T11:43:59.194511+00:00
-- url     : https://prove2.me/submissions/922c0284-65d7-4636-a9b3-6eb474e556a9

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_b9.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_MapCompExtMap
import Theorems.hex_7f.hex_2b.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_map_comp_extMap_acd7d8ffe096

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
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
noncomputable section
variable {ι : Type} [Fintype ι] [DecidableEq ι] {n : ι → ℕ} {P : ArithVariety n}
namespace GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
theorem _root_.solution (D : Heights.AddBlockData P) :
    (AddBlockData.ofObjects D).ext = D.extIdeal := by
  ext f
  show mConeMap (AddBlockData.ofObjects D).yPlus f = 0 ↔ D.extMap f = 0
  have h : MvPolynomial.map (funFieldEquiv P : P.FunField →+* FunField P) (D.extMap f) =
      mConeMap (AddBlockData.ofObjects D).yPlus f :=
    RingHom.congr_fun (map_comp_extMap D) f
  constructor
  · intro h0
    apply MvPolynomial.map_injective _ (funFieldEquiv P).injective
    rw [map_zero]
    exact h.trans h0
  · intro h0
    exact h.symm.trans (by rw [h0, map_zero])
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
