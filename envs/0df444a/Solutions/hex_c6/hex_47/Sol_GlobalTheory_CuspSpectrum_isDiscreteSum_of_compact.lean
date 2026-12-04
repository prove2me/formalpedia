-- Prove2me | solution 1 for GlobalTheory.CuspSpectrum.isDiscreteSum_of_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T16:23:41.551383+00:00
-- url     : https://prove2.me/submissions/f756f172-497c-4b65-b5ae-a8613f577204

import Mathlib
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_31.hex_b7.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsCompactOperatorOfIsHilbertSchmidt
import Definitions.hex_cc.hex_a9.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_IsClosedEmbeddingOfLocallyCompact
import Definitions.hex_8a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonarchimedeanGroupOfIsCompactIsOpen
import Definitions.hex_9e.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMapInfFinEquivEqProd
import Definitions.hex_58.hex_83.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsCompOfIsTraceClass
import Definitions.hex_4a.hex_12.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_CuspDiscreteDecompositionOfTraceClass
import Theorems.hex_65.hex_0e.Thm_GlobalTheory_CuspSpectrum_isDiscreteSum_of_repOp
import Theorems.hex_ff.hex_2c.Thm_GlobalTheory_CuspSpectrum_exists_RcuspOp_ne_zero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_f0.hex_bb.Thm_GlobalTheory_Cusp_isUnitaryRep_Rcusp
import Theorems.hex_da.hex_22.Thm_GlobalTheory_Orb_continuous_of_mem_ccAd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta MeasureTheory Set Filter NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.OpTrace GlobalTheory.Cusp GlobalTheory.AutMult GlobalTheory.DiscreteSum GlobalTheory.Orb GlobalTheory.AdelicU GlobalTheory.SplitWeil
open scoped Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory
open GlobalTheory.CuspSpectrum
variable {D : D7} {V : HSp D} {μ : Measure (GA D V)} [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
namespace GlobalTheory.CuspSpectrum
theorem _root_.solution (h : ∀ f ∈ CcGA V, IsCompactOperator (RcuspOp V μ f)) : IsDiscreteSum (Rcusp V μ) := by
  refine isDiscreteSum_of_repOp (isUnitaryRep_Rcusp V μ) μ fun v hv => ?_
  obtain ⟨f, hf, h0⟩ := exists_RcuspOp_ne_zero hv
  exact ⟨f, (continuous_of_mem_ccAd hf).1, (continuous_of_mem_ccAd hf).2, h f hf, h0⟩
end GlobalTheory.CuspSpectrum
