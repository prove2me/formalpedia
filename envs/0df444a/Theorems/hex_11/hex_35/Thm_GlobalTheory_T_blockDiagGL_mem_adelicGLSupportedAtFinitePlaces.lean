-- Prove2me | Theorems.hex_11.hex_35.Thm_GlobalTheory_T_blockDiagGL_mem_adelicGLSupportedAtFinitePlaces
-- name    : GlobalTheory.T.blockDiagGL_mem_adelicGLSupportedAtFinitePlaces
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T05:39:46.323086+00:00
-- url     : https://prove2.me/theorems/1135f1f6-abb7-57cb-9773-23c54df9582b
-- title:
--   T: block Diag GL mem adelic GLSupported At Finite Places
-- statement:
--   The T construction uses the block Diag GL mem adelic GLSupported At Finite Places property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockDiagGLMemAdelicGLSupportedAtFinitePlacesStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockDiagGLMemAdelicGLSupportedAtFinitePlacesStatement.lean#L8-L9

import Mathlib
import Definitions.hex_67.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDiagGLMemAdelicGLSupportedAtFinitePlaces
import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_ba.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDiagGLMemAdelicGLSupportedAtFinitePlacesStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.SchurExt
open scoped ContDiff Topology
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.blockDiagGL_mem_adelicGLSupportedAtFinitePlaces : ∀ (E : Type) [Field E] [NumberField E] (m r : ℕ) (S : Finset (HeightOneSpectrum (𝓞 E))), ∀ h ∈ GlobalTheory.JSW.supS E (m + 1) S, GroundTheory.Automorphic.FourierWhittaker.blockGL (by omega : m + 1 ≤ m + r + 1 + 1) h ∈ GlobalTheory.JSW.supS E (m + r + 1 + 1) S := by sorry
