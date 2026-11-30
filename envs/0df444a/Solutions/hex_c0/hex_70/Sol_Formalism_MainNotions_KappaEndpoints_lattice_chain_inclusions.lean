-- Prove2me | solution 1 for Formalism.MainNotions.KappaEndpoints.lattice_chain_inclusions
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:45:57.928498+00:00
-- url     : https://prove2.me/submissions/54434163-ecd8-40e5-b397-0e6892d40ffa

import Definitions.hex_eb.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_IdentityCellAdmissibleOfNormalisation
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_52.hex_68.Def_Formalism_FlagUnipotentLattices_AutBoundOfMinkowskiBound
import Definitions.hex_a3.hex_a0.Def_Formalism_FlagUnipotentLattices_LiftFixesBaseVector
import Definitions.hex_0c.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ParabolicSumAdmissibleOfParabolic
import Definitions.hex_78.hex_0a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NormAdditiveCharacterTypePrimeEqOne
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_40.hex_20.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilySeparationBound
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_b9.hex_af.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_HypothesesNumericalConsequences
import Definitions.hex_4b.hex_9a.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_Minkowski
import Definitions.hex_8b.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_FamilyPacketOfEquivalentStatement
import Definitions.hex_08.hex_8d.Def_Formalism_FlagUnipotentLattices_IdealCountLeWAsm
import Definitions.hex_51.hex_51.Def_Formalism_FlagUnipotentLattices_IotaCountFullAsm
import Definitions.hex_61.hex_85.Def_Formalism_FlagUnipotentLattices_ValuationProductBound
import Definitions.hex_b0.hex_9b.Def_Formalism_FlagUnipotentLattices_GramSubmersionSplit
import Definitions.hex_80.hex_96.Def_Formalism_SharpRestriction_CuspSpanNormBounds_KappaEndpoints
import Theorems.hex_a7.hex_bf.Thm_Formalism_MainNotions_KappaEndpoints_chk_I_le_La
import Theorems.hex_29.hex_13.Thm_Formalism_MainNotions_KappaEndpoints_chk_Thp_le_La
import Theorems.hex_b7.hex_f4.Thm_Formalism_MainNotions_KappaEndpoints_chk_La_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open Formalism Formalism.MainNotions Formalism.MainNotions.KappaEndpoints
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions.KappaEndpoints
theorem _root_.solution {D : D7} (X : TermTie D) {u u' : D.what₂.Word} (t : D.s.Term u u') :
    toO (hS D) (LatticeIndexAndWeightTheory.Iof X t) ≤ LatticeIndexAndWeightTheory.ThP X t ∧ LatticeIndexAndWeightTheory.ThP X t ≤ LatticeIndexAndWeightTheory.LaP X t ∧ LatticeIndexAndWeightTheory.LaP X t ≤ LatticeIndexAndWeightTheory.SublatticeInterSubspace X t := by
  have hΛ := (X.fixed t).1
  have hz := (X.fixed t).2.2.1.2
  have hz' := (X.lift' t).2
  refine ⟨le_sup_right, sup_le ?_ ?_, ?_⟩
  · exact chk_Thp_le_La (X.abelian₂ t) hΛ (gS D) (X.fl t) (X.fl' t) hz hz'
  · exact chk_I_le_La (X.abelian₂ t) hΛ (gS D) (X.fl t) (X.fl' t) hz hz'
  · exact chk_La_le (X.abelian₂ t) (gS D) (X.fl t) (X.fl' t)
end Formalism.MainNotions.KappaEndpoints
