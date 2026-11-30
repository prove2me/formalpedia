-- Prove2me | Theorems.hex_00.hex_83.Thm_P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_TriStep_minorIJ_one_self__af1d758c4524
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_TriStep_minorIJ_one_self__af1d758c4524
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T10:31:06.535355+00:00
-- url     : https://prove2.me/theorems/008381b2-f2ed-54e2-9cf8-0d81255aae2c
-- title:
--   P2 M Global Theory Companion Theory Ar PB WSq Sec Tri Step minor IJ one self  af1d758c4524: P2 M Global Theory Companion Theory Ar PB WSq Sec Tri Step minor IJ one self  af1d758c4524
-- statement:
--   The P2 M Global Theory Companion Theory Ar PB WSq Sec Tri Step minor IJ one self  af1d758c4524 construction uses the P2 M Global Theory Companion Theory Ar PB WSq Sec Tri Step minor IJ one self  af1d758c4524 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BlockTriangularOfProportionalMinors.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/BlockTriangularOfProportionalMinors.lean#L25-L26

import Mathlib
import Definitions.hex_6b.hex_af.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsLocSec
import Definitions.hex_4e.hex_39.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_MinorIJMap
import Definitions.hex_2b.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockDiagonalMinorVanishing
import Definitions.hex_e1.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_BlockTriangularOfProportionalMinors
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
open GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.CovMap.LocImg
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.PB.WSq GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec GlobalTheory.CompanionTheory.Ar.PB.WSq.Sec.TriStep
open GlobalTheory.CompanionTheory.Ar.PB.MinorCalc
variable {N : ℕ}

theorem P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_TriStep_minorIJ_one_self__af1d758c4524 (S : Finset (Fin N)) : minorIJ (1 : Matrix (Fin N) (Fin N) ℂ) S S = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«PB».«WSq».«Sec».«TriStep».«minorIJ_one_self'» := P2M_GlobalTheory_CompanionTheory_Ar_PB_WSq_Sec_TriStep_minorIJ_one_self__af1d758c4524
