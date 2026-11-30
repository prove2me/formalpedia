-- Prove2me | Theorems.hex_18.hex_2f.Thm_GlobalTheory_CompanionTheory_Ar_Crv_SubQuot_finite_not_le_one
-- name    : GlobalTheory.CompanionTheory.Ar.Crv.SubQuot.finite_not_le_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T10:39:16.176753+00:00
-- url     : https://prove2.me/theorems/182f2212-9d80-5af8-86f5-3bbf8464dabe
-- title:
--   Sub Quot: finite not le one
-- statement:
--   The Sub Quot construction uses the finite not le one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SubAndQuotientBundles.lean#L12-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/SubAndQuotientBundles.lean#L12-L20

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_f0.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeBasisAdaptedToSubspaceStatement
import Definitions.hex_75.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubAndQuotientBundles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Crv GlobalTheory.CompanionTheory.Ar.Crv.SubQuot
open GlobalTheory.CompanionTheory.Ar.Crv
variable {K : Type} [Field K] (C : ACurve K)

theorem GlobalTheory.CompanionTheory.Ar.Crv.SubQuot.finite_not_le_one (a : K) : {i | ¬ C.v i a ≤ 1}.Finite := by sorry
