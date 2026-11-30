-- Prove2me | Theorems.hex_3f.hex_b2.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_smooth_invAdj
-- name    : GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.smooth_invAdj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T09:34:47.488163+00:00
-- url     : https://prove2.me/theorems/3fb2513d-3010-595e-9a9a-d1c40ba3cd41
-- title:
--   Mdl: smooth inv Adj
-- statement:
--   The Mdl construction uses the smooth inv Adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmoothAdjoinInverse.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SmoothAdjoinInverse.lean#L26-L33

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Definitions.hex_4e.hex_89.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothAdjoinInverse
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl

theorem GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.smooth_invAdj : ∀ (Ω : Type) [Field Ω] [Algebra ℚ Ω] (A : Subalgebra ℚ Ω) (g : Ω), g ∈ A → g ≠ 0 →
    Algebra.Smooth ℚ A → Algebra.Smooth ℚ (invAdj A g) := by sorry
