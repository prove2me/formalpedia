-- Prove2me | Theorems.hex_0e.hex_47.Thm_GlobalTheory_HenQ_valued_det_of_KGL
-- name    : GlobalTheory.HenQ.valued_det_of_KGL
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T16:36:56.936396+00:00
-- url     : https://prove2.me/theorems/0e476332-7321-4515-96e8-26a446c01846
-- title:
--   Hen Q: valued det of KGL
-- statement:
--   The Hen Q construction uses the valued det of KGL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormEqOfValuedEq.lean#L12-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormEqOfValuedEq.lean#L12-L30

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_d3.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixSchwartz
import Definitions.hex_4b.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEqOfValuedEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix GroundTheory.Global GroundTheory.Automorphic.GJMatrix GlobalTheory.HenQ
open GlobalTheory.CuspRep (GA Af Ad ratGL finGL locGL pFin pLoc)
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.HenQ
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.HenQ.valued_det_of_KGL {w : HeightOneSpectrum (𝓞 K)} {n : ℕ} {g : GL (Fin n) (w.adicCompletion K)}
    (hg : g ∈ GlobalTheory.LFun.KGL w n) : Valued.v g.val.det = 1 := by sorry
