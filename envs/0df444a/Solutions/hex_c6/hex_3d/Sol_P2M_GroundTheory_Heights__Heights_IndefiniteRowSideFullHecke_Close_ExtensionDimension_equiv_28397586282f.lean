-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ExtensionDimension_equiv_28397586282f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:42:40.349001+00:00
-- url     : https://prove2.me/submissions/2912776b-29fa-490a-beb1-f8f10def01e4

import Mathlib
import Definitions.hex_a4.hex_e9.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_Statements
import Definitions.hex_b5.hex_cf.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_SectionInjectivityHypothesesProjectiveLine
import Definitions.hex_4c.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_FunFieldEquivMemChartRingIff
import Definitions.hex_a1.hex_95.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_ExistsChartFormsIffIsFormSystem
import Definitions.hex_b9.hex_48.Def_GroundTheory_HeightsAndTheta_Heights_WeightedHomogeneous_MapCompExtMap
import Theorems.hex_f2.hex_41.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_ext_ofObjects_c4e89e7f0e83
import Theorems.hex_cd.hex_4d.Thm_P2M_GroundTheory_Heights__Heights_IndefiniteRowSideFullHecke_Close_AddBlockData_ofObjects_toObjects_64353b48243f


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
namespace ExtensionDimension
theorem _root_.solution :
    GroundTheory.Heights₂.Heights.ExtensionDimension.Statement ↔ GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close.ExtensionDimension.Statement := by
  constructor
  · intro h ι _ _ n P D
    obtain ⟨E, rfl⟩ : ∃ E, AddBlockData.ofObjects E = D :=
      ⟨AddBlockData.toObjects D, AddBlockData.ofObjects_toObjects D⟩
    rw [ext_ofObjects]
    exact h ι n P E
  · intro h ι _ _ n P D
    have := h ι n P (AddBlockData.ofObjects D)
    rw [ext_ofObjects] at this
    exact this
end ExtensionDimension
end GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Close
