-- Prove2me | Theorems.hex_07.hex_7f.Thm_GlobalTheory_CompanionTheory_Ar_Plug_FinTr_Approx_nval_transfer
-- name    : GlobalTheory.CompanionTheory.Ar.Plug.FinTr.Approx.nval_transfer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T11:37:09.57969+00:00
-- url     : https://prove2.me/theorems/077f5cc8-3046-5dc4-b17c-71ef4416cdd8
-- title:
--   Approx: nval transfer
-- statement:
--   The Approx construction uses the nval transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WeightSectionComponentValue.lean#L117-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/WeightSectionComponentValue.lean#L117-L147

import Mathlib
import Definitions.hex_63.hex_41.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ModelSmall
import Definitions.hex_34.hex_d0.Def_Development_AutomorphicSpectrum_Statements_TowerExistence_GoodTowerExistsX
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_4e.hex_0f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_OverLaUnique
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterNamed
import Definitions.hex_23.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterSt
import Definitions.hex_57.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelSigBijective
import Definitions.hex_7b.hex_7e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntMemModelSmall
import Definitions.hex_4f.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdZpowLe
import Definitions.hex_ee.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AllWeightSectionsCompat
import Definitions.hex_46.hex_29.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_EvaluationLawsGenericFramesAtlasHold
import Definitions.hex_b4.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_NotFamConstZero
import Definitions.hex_62.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicApproximationCompleteDvrStatement
import Definitions.hex_69.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IntegralFrameSubalgebraRelayStatement
import Definitions.hex_fe.hex_34.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FrameChartNonzeroDenominatorStatement
import Definitions.hex_19.hex_07.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeightSectionComponentValue
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Rec GlobalTheory.CompanionTheory.Ar.Plug
attribute [-instance] GlobalTheory.CompHt.fintypePsi
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Plug GlobalTheory.CompanionTheory.Ar.Plug.FinTr GlobalTheory.CompanionTheory.Ar.Plug.FinTr.Approx

theorem GlobalTheory.CompanionTheory.Ar.Plug.FinTr.Approx.nval_transfer {T T' : CDVR} {e₀ e' : ℕ} (he₀ : 0 < e₀) (he' : 0 < e') {I : Type} [Fintype I] (ex : I → ℤ)
    (t₀ : I → T.Frˣ) (t' : I → T'.Frˣ)
    (hvt : ∀ i, ex i ≠ 0 → vV T'.V ((t' i : T'.Frˣ) : T'.Fr) * (e₀ : ℤ) = (e' : ℤ) * vV T.V ((t₀ i : T.Frˣ) : T.Fr))
    {a a' : T.Fr} (φ : T.Fr →+* T'.Fr) (hφ : ∀ x : T.Fr, x ≠ 0 → vV T'.V (φ x) * (e₀ : ℤ) = (e' : ℤ) * vV T.V x)
    (ha : a ≠ 0) (hclose : a' = a ∨ vV T.V a < vV T.V (a' - a)) :
    nval T'.V e' (((∏ i, t' i ^ ex i : T'.Frˣ) : T'.Fr) * φ a') = nval T.V e₀ (((∏ i, t₀ i ^ ex i : T.Frˣ) : T.Fr) * a) := by sorry
