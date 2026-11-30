-- Prove2me | Theorems.hex_2e.hex_19.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_StepExpr_detFac_ne_zero__cc3fd7351066
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_StepExpr_detFac_ne_zero__cc3fd7351066
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T10:31:14.61329+00:00
-- url     : https://prove2.me/theorems/2e192121-1551-58c0-b98e-8e8694ef703c
-- title:
--   P2 M Global Theory Companion Theory Ar PB Cov Graph Step Expr det Fac ne zero  cc3fd7351066: P2 M Global Theory Companion Theory Ar PB Cov Graph Step Expr det Fac ne zero  cc3fd7351066
-- statement:
--   The P2 M Global Theory Companion Theory Ar PB Cov Graph Step Expr det Fac ne zero  cc3fd7351066 construction uses the P2 M Global Theory Companion Theory Ar PB Cov Graph Step Expr det Fac ne zero  cc3fd7351066 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverFramesPullback.lean#L36-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/FlagCoverFramesPullback.lean#L36-L42

import Definitions.hex_f7.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_TransPtBase
import Definitions.hex_c1.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockMinorSumFrameIdentityStatement
import Definitions.hex_5f.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_FlagCoverFramesPullback
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial MeasureTheory Filter Topology Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 GlobalTheory.CompanionTheory.Ar.PB GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.LowerBoundFree
open scoped ComplexOrder Classical
open GlobalTheory.CompanionTheory.Ar.PB.CovGraph
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.CovGraph GlobalTheory.CompanionTheory.Ar.PB.CovGraph.StepExpr
variable {R S : Type} [CommRing R] [CommRing S] {N : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_StepExpr_detFac_ne_zero__cc3fd7351066 {E : Type} [Field E] {j : ℕ} (hj : j ≤ N) (i : Fin N) {T : Matrix (Fin N) (Fin N) E}
    (hT : IsBlockDiag j T) (hd : T.det ≠ 0) : detFac j i T ≠ 0 := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«PB».«CovGraph».«StepExpr».«detFac_ne_zero'» := P2M_GlobalTheory_CompanionTheory_Ar_PB_CovGraph_StepExpr_detFac_ne_zero__cc3fd7351066
