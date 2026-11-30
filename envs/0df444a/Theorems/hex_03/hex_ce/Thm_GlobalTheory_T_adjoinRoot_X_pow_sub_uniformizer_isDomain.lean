-- Prove2me | Theorems.hex_03.hex_ce.Thm_GlobalTheory_T_adjoinRoot_X_pow_sub_uniformizer_isDomain
-- name    : GlobalTheory.T.adjoinRoot_X_pow_sub_uniformizer_isDomain
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T01:14:23.356382+00:00
-- url     : https://prove2.me/theorems/03cecade-4b8d-4be5-9028-d640deb0559f
-- title:
--   T: adjoin Root X pow sub uniformizer is Domain
-- statement:
--   The T construction uses the adjoin Root X pow sub uniformizer is Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinRootXPowSubUniformizerIsDomainStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdjoinRootXPowSubUniformizerIsDomainStatement.lean#L8-L9

import Mathlib
import Definitions.hex_e2.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootXPowSubUniformizerIsDomain
import Mathlib
import Definitions.hex_cd.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdjoinRootXPowSubUniformizerIsDomainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1000000
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adjoinRoot_X_pow_sub_uniformizer_isDomain : ∀ (R : Type) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (π : R) (e : ℕ), Irreducible π → 0 < e → IsDomain (AdjoinRoot (Polynomial.X ^ e - Polynomial.C π : Polynomial R)) := by sorry
