-- Prove2me | Theorems.hex_45.hex_be.Thm_GlobalTheory_SchurExt_idemS_mul_sInf
-- name    : GlobalTheory.SchurExt.idemS_mul_sInf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:47:30.315535+00:00
-- url     : https://prove2.me/theorems/45be39d3-d462-55c2-b991-5f35a3810362
-- title:
--   Schur Ext: idem S mul s Inf
-- statement:
--   The Schur Ext construction uses the idem S mul s Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicGLProjectionsMulInfiniteAdelicGL.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/AdelicGLProjectionsMulInfiniteAdelicGL.lean#L10-L11

import Mathlib
import Definitions.hex_b9.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsIdempotentElemIdemSf
import Definitions.hex_47.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLProjectionsMulInfiniteAdelicGL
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
open GlobalTheory GlobalTheory.SchurExt
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem GlobalTheory.SchurExt.idemS_mul_sInf (S : Finset (HeightOneSpectrum (𝓞 E))) (x : Cinf E) : idemS S * sInf E x = sInf E x := by sorry
