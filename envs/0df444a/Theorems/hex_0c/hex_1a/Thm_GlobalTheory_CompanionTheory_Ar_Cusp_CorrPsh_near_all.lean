-- Prove2me | Theorems.hex_0c.hex_1a.Thm_GlobalTheory_CompanionTheory_Ar_Cusp_CorrPsh_near_all
-- name    : GlobalTheory.CompanionTheory.Ar.Cusp.CorrPsh.near_all
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T13:25:31.240351+00:00
-- url     : https://prove2.me/theorems/0c1affe5-c472-586f-b565-793dfc73d945
-- title:
--   Corr Psh: near all
-- statement:
--   The Corr Psh construction uses the near all property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspIntersectionPositive.lean#L210-L265
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CuspIntersectionPositive.lean#L210-L265

import Mathlib
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_5c.hex_cc.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_BdryChart
import Definitions.hex_1f.hex_a6.Def_ReciprocityTheory_AnalyticForms_PlurisubharmonicFunctions_IsPshLocallyIntegrableStatement
import Definitions.hex_80.hex_9f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatDegree
import Definitions.hex_1c.hex_cf.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_NineGeoU
import Definitions.hex_01.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeIPOfFibreLatVec
import Definitions.hex_7e.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspVolumeMiddle
import Definitions.hex_0d.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_ContinuousHermitianMatrixFamilyStatement
import Definitions.hex_ff.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_LogDetEigenFramePlurisubharmonicStatement
import Definitions.hex_a8.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataHodgeBoundStatement
import Definitions.hex_63.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentDataIntersectionBoundStatement
import Definitions.hex_f6.hex_52.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_PlurisubharmonicLocalStatement
import Definitions.hex_27.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspIntersectionPositive
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.CorrPsh
open ReciprocityTheory.AnForm.A (IsPsh)
open _root_.Metric GlobalTheory.CompanionTheory.Ar.Cusp.CuspCorrespondence
open GroundTheory.Heights₂.Heights.Regular (logCover expCover)
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H}
  {Xo : ∀ l : Tor.Level H, Moduli D l} {l : Tor.Level H} {c : Coeff l}
  {Y : Model (Xo l) c (algebraMap (𝓞 c.F) c.F)} {II : IntersectionSystem} {K : Type} [Fintype K]
  {J : K → Type} [∀ k, Fintype (J k)] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {W : _root_.GlobalTheory.CompanionTheory.Ar.CMType H → Type}
  [∀ τ, AddCommGroup (W τ)] [∀ τ, Module Ω (W τ)]
  {Dc : ComponentData II (_root_.GlobalTheory.CompanionTheory.Ar.CMType H) K J Ω W} {Hd : HodgeData Dc} {S₀ : Finset ℕ}

theorem GlobalTheory.CompanionTheory.Ar.Cusp.CorrPsh.near_all (hG : Top.Given) (Or : CptOrigin Y S₀ Dc Hd) {U : ((Σ k, J k) → ℂ) → ℝ}
    (hU : Or.𝔐.IsCuspWeight Or.sm U) (a : Fin Dc.nCharts) (t₀ : Fin (Fintype.card (_root_.GlobalTheory.CompanionTheory.Ar.CMType H) * Dc.j * (Dc.N - Dc.j)) → ℂ) (ht₀ : t₀ ∈ offBd Dc a) :
    (∃ V : Set (Fin (Fintype.card (_root_.GlobalTheory.CompanionTheory.Ar.CMType H) * Dc.j * (Dc.N - Dc.j)) → ℂ), IsOpen V ∧ t₀ ∈ V ∧ IsPsh V (fun t => phMu Hd ((Dc.chart a).γ t)) ∧
      ContinuousOn (fun t => phMu Hd ((Dc.chart a).γ t)) V) ∧
    ∃ V : Set (Fin (Fintype.card (_root_.GlobalTheory.CompanionTheory.Ar.CMType H) * Dc.j * (Dc.N - Dc.j)) → ℂ), IsOpen V ∧ t₀ ∈ V ∧ IsPsh V (fun t => corrW Hd U ((Dc.chart a).γ t)) ∧
      ContinuousOn (fun t => corrW Hd U ((Dc.chart a).γ t)) V := by sorry
