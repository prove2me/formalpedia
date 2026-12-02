-- Prove2me | Theorems.hex_01.hex_22.Thm_GlobalTheory_CompanionTheory_Ar_Pub_CxPosLocal_nrm_mem_setFibre
-- name    : GlobalTheory.CompanionTheory.Ar.Pub.CxPosLocal.nrm_mem_setFibre
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T18:15:05.967152+00:00
-- url     : https://prove2.me/theorems/01227fca-3096-57d5-8720-d5e945c9fd22
-- title:
--   Cx Pos Local: nrm mem set Fibre
-- statement:
--   The Cx Pos Local construction uses the nrm mem set Fibre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FibreDensityIndependentProjection.lean#L53-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FibreDensityIndependentProjection.lean#L53-L67

import Mathlib
import Definitions.hex_17.hex_d9.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__PoincareLelong_e61d89ea90cf58ae
import Definitions.hex_cd.hex_cd.Def_P2M_Def_Development_AutomorphicSpectrum_PublishedTheorems_Metrics__SheetDensityEqSetSheetDensity_cb85824e9bfdd8ba
import Definitions.hex_04.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRed
import Definitions.hex_ed.hex_7a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterRedF
import Definitions.hex_71.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGood
import Definitions.hex_ae.hex_5d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterDivSupp
import Definitions.hex_99.hex_6b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSheet
import Definitions.hex_4d.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterFib
import Definitions.hex_d5.hex_5f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxPosDens
import Definitions.hex_a5.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_CxSimple
import Definitions.hex_37.hex_9d.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ChartDensityIntegrable
import Definitions.hex_02.hex_8e.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PPtsPosPartLocal
import Definitions.hex_ea.hex_c2.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FibreDensityIndependentProjection
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Pub GlobalTheory.CompanionTheory.Ar.Pub.CxPosLocal
open MvPolynomial MeasureTheory Filter Topology ReciprocityTheory.ChartRestriction.G.Geo GlobalTheory.CompanionTheory.Ar.Pub.CxInt GlobalTheory.CompanionTheory.Ar.Pub.CxComp
open GroundTheory.Heights₂.Heights.PtsPosPartLocal
open ReciprocityTheory.AnForm.R (conePts)
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)] {e : ℕ}
variable {Ψ : (((k : K) → ι k) → ℂ) →ₗ[ℂ] (Fin (e + 1) → ℂ)}

theorem GlobalTheory.CompanionTheory.Ar.Pub.CxPosLocal.nrm_mem_setFibre {S : Set ((Σ k, ι k) → ℂ)} (hSs : ScaleStable S) (k0 : K)
    {z' : (Σ k, ι k) → ℂ} (hz' : z' ∈ S) (h0 : Ψ (segre z') 0 ≠ 0) :
    nrm Ψ (segre z') ∈ setFibre S Ψ (crd Ψ (segre z')) := by sorry
