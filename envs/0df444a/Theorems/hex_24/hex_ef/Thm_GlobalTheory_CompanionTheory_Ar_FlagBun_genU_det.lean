-- Prove2me | Theorems.hex_24.hex_ef.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_genU_det
-- name    : GlobalTheory.CompanionTheory.Ar.FlagBun.genU_det
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T09:33:26.188874+00:00
-- url     : https://prove2.me/theorems/24ef70b6-27f4-4722-a684-e10fbf31d302
-- title:
--   Flag Bun: gen U det
-- statement:
--   The Flag Bun construction uses the gen U det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericFlagOverGenericField.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/GenericFlagOverGenericField.lean#L24-L29

import Mathlib
import Definitions.hex_4e.hex_48.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordTieCompEquiv
import Definitions.hex_61.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericFlagOverGenericField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun
open AlgebraicGeometry CategoryTheory
variable {Ω : Type} [Field Ω] {E : Type} [AddCommGroup E] [Module Ω E] {S : Type} {r : S → ℕ}

theorem GlobalTheory.CompanionTheory.Ar.FlagBun.genU_det (s : S) : (genU Ω r s).det = 1 := by sorry
