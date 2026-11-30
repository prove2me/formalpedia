-- Prove2me | solution 1 for GlobalTheory.DegCnt.WtSkew.normalForm_baseLattice_le_dualSpan_sup_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T00:53:17.331121+00:00
-- url     : https://prove2.me/submissions/0e8d1dc7-d23d-4278-b260-3782f62c8448

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_4b.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RelIndexCongruenceSubgroupLeAbsNormPowStatement
import Definitions.hex_1e.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummaryStatement
import Definitions.hex_64.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummaryStatement
import Definitions.hex_4a.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairInnerLatticesUnimodularPrimitiveStatement
import Definitions.hex_c4.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StabilizerHermitianLatticeOfDeepStarCongruenceStatement
import Definitions.hex_f2.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormInvVolSkewLayerLe
import Theorems.hex_8f.hex_e7.Thm_GlobalTheory_DegCnt_WtSkew_line_le
import Theorems.hex_15.hex_55.Thm_GlobalTheory_DegCnt_WtSkew_e_mem_X
import Theorems.hex_af.hex_d1.Thm_GlobalTheory_DegCnt_WtSkew_lastVector_mem_jointSpan_left
import Theorems.hex_42.hex_46.Thm_Formalism_HermitianLatticeCounting_P_e_mem_X
import Theorems.hex_8e.hex_08.Thm_Formalism_HermitianLatticeCounting_P_lastVector_mem_jointSpan_left
import Theorems.hex_02.hex_97.Thm_GlobalTheory_DegCnt_InnerLat_e_mem_X
import Theorems.hex_51.hex_b6.Thm_GlobalTheory_DegCnt_InnerLat_line_le
import Theorems.hex_94.hex_90.Thm_GlobalTheory_UnipStab_e_mem_X


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegCnt GlobalTheory.DegCnt.WtSkew
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
namespace GlobalTheory.DegCnt.WtSkew
theorem _root_.solution (N : NF H r) : N.P0 ≤ rs (𝓞 K) (V0 N.F N.F' ⊔ N.Ist) := by
  unfold NF.P0
  refine sup_le (sup_le (sup_le (iSup_le fun a => line_le ?_) (iSup_le fun a => iSup_le fun _ => line_le ?_))
    (line_le ?_)) (iSup_le fun a => iSup_le fun ha => line_le ?_)
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_left (e_mem_X _ a)))
  · exact Submodule.mem_sup_left (Submodule.mem_sup_left (Submodule.mem_sup_right (e_mem_X _ a)))
  · exact Submodule.mem_sup_left (lastVector_mem_jointSpan_left _ _)
  · exact Submodule.mem_sup_right (Submodule.subset_span ⟨a, ha, rfl⟩)
end GlobalTheory.DegCnt.WtSkew
