-- Prove2me | solution 2 for GlobalTheory.Mem.Th.mem_KfinS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T07:51:20.248126+00:00
-- url     : https://prove2.me/submissions/3bc23473-751e-4088-b58e-747088b4da44

import Mathlib
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_21.hex_9c.Def_Development_AbelianVarietyTheory_BlockTheory_HeightDefect_OmegaUpDownForms
import Definitions.hex_0c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_MemberDatumOfFlagTie
import Definitions.hex_23.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_EqNegOfCommute
import Definitions.hex_4a.hex_23.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSubmoduleThetaFunctions
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsFundamentalDomainOfHaar
import Definitions.hex_e4.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_IsCuspFunIffConstTerm
import Definitions.hex_05.hex_9d.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NotHasInfExpThird
import Definitions.hex_cb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsInfFamFamily
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagSingleSingle
import Definitions.hex_ba.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_AdelicDataRowMeasureScaleTrivialTuple
import Theorems.hex_4a.hex_63.Thm_GlobalTheory_Mem_Th_mem_ThS
import Theorems.hex_61.hex_d9.Thm_GlobalTheory_Mem_Th_OrthDec_exists_rel
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_d4.hex_53.Thm_GlobalTheory_FockCompare_isPolFock_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Th
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Mem.Th
theorem _root_.solution {ψ : AddChar (AF D.host.F) ℂ} {θ : InfF D} (hθ : IsInfFam θ) (hψ : IsStdChar D ψ (-1)) (Dc : OrthDec D)
    {V W : HSp D} (hV : V.SigOK) (hW : W.SigOK) (Φ : ThS ψ V W) :
    Φ ∈ KfinS ψ θ Dc V W ↔ IsPolFock ψ θ V W (Dc.cpt V) (Dc.cpt W) Φ.1 := by
  obtain ⟨s, hs⟩ := Dc.exists_rel hV
  obtain ⟨s', hs'⟩ := Dc.exists_rel hW
  have key := fun Φ : ThS ψ V W => GlobalTheory.FockCompare.isPolFock_iff hθ hψ hV hW hs hs' (mem_ThS.1 Φ.2)
  refine ⟨fun h => (key Φ).2 ?_, fun h => Submodule.subset_span h⟩
  exact (Submodule.span_le.2 fun g hg => (key g).1 hg :
    KfinS ψ θ Dc V W ≤ (GlobalTheory.IndefiniteRowSideFullHecke.FockOrthogonalDecomposition.polFun ψ θ V W s s').comap (ThS ψ V W).subtype) h
end GlobalTheory.Mem.Th
