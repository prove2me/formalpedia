-- Prove2me | Theorems.hex_29.hex_10.Thm_GlobalTheory_CompanionTheory_UnfoldingAlt_TiDeriv_ti_infEmb_expG
-- name    : GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv.ti_infEmb_expG
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:25.751668+00:00
-- url     : https://prove2.me/theorems/291023c3-307f-5f97-88d5-a050d287b944
-- title:
--   Ti Deriv: ti inf Emb exp G
-- statement:
--   The Ti Deriv construction uses the ti inf Emb exp G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieActionCompTransposeInv.lean#L58-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LieActionCompTransposeInv.lean#L58-L64

import Mathlib
import Definitions.hex_77.hex_af.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CstD
import Definitions.hex_cf.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LieActionCompTransposeInv
import Theorems.hex_79.hex_9c.Thm_GroundTheory_Automorphic_AutomorphicForm_isExpLieAlgebra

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

theorem GlobalTheory.CompanionTheory.UnfoldingAlt.TiDeriv.ti_infEmb_expG (Y Z : archLie ℚ 3)
    (hZ : (Z : ArchMatrix ℚ 3) = archT (-(Y : ArchMatrix ℚ 3))) :
    ti (infEmb ℚ 3 ((isExpLieAlgebra ℚ 3).expG Y)) = infEmb ℚ 3 ((isExpLieAlgebra ℚ 3).expG Z) := by sorry
