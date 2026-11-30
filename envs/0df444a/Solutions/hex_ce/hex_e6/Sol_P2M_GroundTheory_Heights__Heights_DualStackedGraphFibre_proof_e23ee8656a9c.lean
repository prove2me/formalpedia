-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_DualStackedGraphFibre_proof_e23ee8656a9c
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:40:17.483446+00:00
-- url     : https://prove2.me/submissions/b33b56e3-fad5-499c-b201-61b72b0b3244

import Mathlib
import Definitions.hex_d2.hex_e0.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExc
import Definitions.hex_59.hex_34.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedDegree
import Definitions.hex_af.hex_07.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualLatticeIndex
import Definitions.hex_ab.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedGraphFibre
import Theorems.hex_13.hex_22.Thm_P2M_GroundTheory_Heights__Heights_StackedGraphFibre_vertR_sub_2b9648a00b0a
import Theorems.hex_ad.hex_c2.Thm_P2M_GroundTheory_Heights__Heights_DualEmbBijective_proof_80ddea4cacea
import Theorems.hex_71.hex_6e.Thm_P2M_GroundTheory_Heights__Heights_DualLatticeBasisExists_proof_9a89227d5e7b
import Theorems.hex_c5.hex_4b.Thm_P2M_GroundTheory_Heights__Heights_DualStackedDegreeAlt_relIndex_stacked_ad0aef5506b1
import Theorems.hex_3d.hex_49.Thm_P2M_GroundTheory_Heights__Heights_DualStackedDegree_proof_50aef93bcde5
import Theorems.hex_b4.hex_21.Thm_P2M_GroundTheory_Heights__Heights_DualTopLatticeChange_proof_2b8c651b3054
import Theorems.hex_aa.hex_01.Thm_P2M_GroundTheory_Heights__Heights_LinesGenIndexDet_proof_45e3ad0c112c
import Theorems.hex_45.hex_89.Thm_P2M_GroundTheory_Heights__Heights_LinesGenIndexTrans_proof_111d4bda05c6
import Theorems.hex_03.hex_91.Thm_P2M_GroundTheory_Heights__Heights_LinesIdealLatticeFG_proof_67d24ec7f127
import Theorems.hex_78.hex_af.Thm_P2M_GroundTheory_Heights__Heights_LinesIsLattice_proof_02d454bfaf2d
import Theorems.hex_0a.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_LinesLatticeBasis_proof_e1dc639893aa


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open StackedGraphFibre
namespace GroundTheory.Heights₂.Heights
namespace DualStackedGraphFibre
theorem _root_.solution (hCyc : DualStackedExcCycle.Statement)
    (hSec : DualStackedExcGeoSecond.Statement) (hFir : DualStackedExcGeoFirst.Statement) :
    DualStackedGraphFibre.Statement := by
  intro K _ _ i F F' T _ _ b b' a hi hlt hcov hab t L hL
  obtain ⟨E, hE, hhor, hEt⟩ := hCyc K i F F' T b b' a hi hlt hcov hab
  have key := vertR_sub (stackedGraph b' a) L (graphSecond t) (C (a t) * graphFirst t) E hhor (hEt t).1
    (hEt t).2
  have ha : ∀ s, a s ≠ 0 := fun s hs =>
    b.ne_zero s (Subtype.ext (by rw [hab s, hs, zero_smul]; rfl))
  refine ⟨fun hall => ?_, fun ⟨j, hj⟩ => ?_⟩
  · have hd : (fun j => (L j).a) = fun _ => degSecond := funext hall
    rw [key, hd, hSec K i F F' T b b' a hi hlt hcov hab E hE, ← DualLatticeIndex.proof K i F F' hlt.le,
      DualStackedDegreeAlt.relIndex_stacked hlt.le b b' a hab,
      Real.log_prod (fun s _ => abs_ne_zero.mpr (Int.cast_ne_zero.mpr (ha s)))]
  · rw [key, hFir K i F F' T b b' a hi hlt hcov hab E hE (fun j => (L j).a) hL ⟨j, hj⟩]
    simp
end DualStackedGraphFibre
end GroundTheory.Heights₂.Heights
