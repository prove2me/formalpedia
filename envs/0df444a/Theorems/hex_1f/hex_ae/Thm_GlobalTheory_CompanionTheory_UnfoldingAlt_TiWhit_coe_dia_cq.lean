-- Prove2me | Theorems.hex_1f.hex_ae.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiWhit_coe_dia_cq
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit.coe_dia_cq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:10:06.920346+00:00
-- url     : https://prove2.me/theorems/1fae435a-bf3b-53bd-9cf7-23c8c7570ca2
-- title:
--   Ti Whit: coe dia cq
-- statement:
--   The Ti Whit construction uses the coe dia cq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCompTransposeInv.lean#L175-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/WhittakerCompTransposeInv.lean#L175-L180

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_47.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerCompTransposeInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3
open Ad3.R (G2 Jd md Dt KA Set0 Coord LInv pt dia2 pri)
open GlobalTheory.CompanionTheory.UnfoldingAlt
open scoped NumberField.AdeleRing ENNReal Pointwise
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit
open GroundTheory.Automorphic.FourierWhittaker

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.TiWhit.coe_dia_cq :
    ((dia cq : G3) : Matrix (Fin 3) (Fin 3) 𝔸[ℚ]) = !![0, 0, 1; 0, -1, 0; 1, 0, 0] := by sorry
