-- Prove2me | Theorems.hex_31.hex_32.Thm_GlobalTheory_CompanionTheory_Ar_Rec_FinRd_Pt_hasVal_mem
-- name    : GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Pt.hasVal_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:43:50.48004+00:00
-- url     : https://prove2.me/theorems/3132ab5e-10c1-5375-88a7-11eedb044b37
-- title:
--   Pt: has Val mem
-- statement:
--   The Pt construction uses the has Val mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginGenericFrameBound.lean#L150-L155
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/RootOriginGenericFrameBound.lean#L150-L155

import Mathlib
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_71.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PartnerPointIntegralModel
import Definitions.hex_28.hex_35.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_FirstFormIffSecondForm
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_40.hex_68.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FrMapComp
import Definitions.hex_57.hex_c8.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NaturalOfChartIndep
import Definitions.hex_b4.hex_1b.Def_Development_WeilBound_CoreStatements_AdicCompleteSpans_MinorC
import Definitions.hex_49.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginGenericFrameBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Inst Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec
open scoped Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Rec.FinRd GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Pt
variable {p : ℕ} [hp : Fact p.Prime]

theorem GlobalTheory.CompanionTheory.Ar.Rec.FinRd.Pt.hasVal_mem {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)] {Ω : Type} [Field Ω]
    {y : (Σ k, ι k) → Ω} {a : K → ℤ} {s : Ω} {z : (Σ k, ι k) → PadicAlgCl p} {w : PadicAlgCl p}
    {L : IntermediateField ℚ_[p] (PadicAlgCl p)} (hz : ∀ i, z i ∈ L) (h : Small.HasVal y a s z w) : w ∈ L := by sorry
