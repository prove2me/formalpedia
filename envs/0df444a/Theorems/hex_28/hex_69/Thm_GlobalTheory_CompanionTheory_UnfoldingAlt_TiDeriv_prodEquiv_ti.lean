-- Prove2me | Theorems.hex_28.hex_69.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiDeriv_prodEquiv_ti
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv.prodEquiv_ti
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:22.650477+00:00
-- url     : https://prove2.me/theorems/28694607-3751-5c83-9bfe-a59472829dda
-- title:
--   Ti Deriv: prod Equiv ti
-- statement:
--   The Ti Deriv construction uses the prod Equiv ti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieActionCompTransposeInv.lean#L27-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieActionCompTransposeInv.lean#L27-L38

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_cf.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionCompTransposeInv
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
open scoped NumberField.AdeleRing ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.UnfoldingAlt GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv.prodEquiv_ti (g : G3) : AdelicGLn.prodEquiv ℚ 3 (ti g) =
    (ti (AdelicGLn.prodEquiv ℚ 3 g).1, ti (AdelicGLn.prodEquiv ℚ 3 g).2) := by sorry
