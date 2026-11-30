-- Prove2me | solution 1 for PositivityTheory.Xgn.A_fam_good2.spanOver_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:46:27.148787+00:00
-- url     : https://prove2.me/submissions/e012dd7b-0250-4ff7-8294-ec9ca09a12d6

import Mathlib
import Definitions.hex_88.hex_8c.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatticeFamily
import Definitions.hex_53.hex_d7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_BundleChernComparison
import Definitions.hex_de.hex_28.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeFamilyModelBundlesStatement
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_49.hex_fd.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XChartNoethFrac
import Definitions.hex_49.hex_62.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFamConstr
import Definitions.hex_17.hex_bf.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ImageLatticeBaseChange
import Definitions.hex_57.hex_ec.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_KernelLatticeBaseChange
import Definitions.hex_38.hex_d8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XSummandOfQuot
import Definitions.hex_53.hex_67.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XDotdualBc
import Definitions.hex_c2.hex_60.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_SmulMemSpan
import Theorems.hex_30.hex_82.Thm_PositivityTheory_Xgn_A_fam_good2_smul_mem_span
import Theorems.hex_f3.hex_80.Thm_PositivityTheory_Xgn_A_flatten_many_smul_mem_span
import Theorems.hex_2a.hex_22.Thm_PositivityTheory_Xgn_A_graph_restrict_bc_smul_mem
import Theorems.hex_4e.hex_59.Thm_PositivityTheory_Xgn_KernelLatticeBaseChange_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg restrictChart fnField ck rootNum SameGeneric LatLE IsPull IsPullBC)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_fam_good2
variable {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω]
variable {V W : Type} [AddCommGroup V] [Module Ω V] [AddCommGroup W] [Module Ω W]
namespace PositivityTheory.Xgn.A_fam_good2
theorem _root_.solution (R : Subalgebra o Ω) (S : Set V) :
    spanOver R S = (Submodule.span R S).toAddSubgroup := by
  apply le_antisymm
  · refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨a, ha, e, he, rfl⟩
    exact (Submodule.span R S).smul_mem ⟨a, ha⟩ (Submodule.subset_span he)
  · intro v hv
    change v ∈ Submodule.span R S at hv
    induction hv using Submodule.span_induction with
    | mem y hy => exact AddSubgroup.subset_closure ⟨1, one_mem _, y, hy, (one_smul _ _).symm⟩
    | zero => exact zero_mem _
    | add y w _ _ hy hw => exact add_mem hy hw
    | smul a y _ hy => exact smul_mem_span R S a.2 hy
end PositivityTheory.Xgn.A_fam_good2
