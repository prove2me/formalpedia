-- Prove2me | Theorems.hex_3e.hex_2f.Thm_GlobalTheory_HenQ_Basic_det_mem_Ov
-- name    : GlobalTheory.HenQ.Basic.det_mem_Ov
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-19T00:38:38.133629+00:00
-- url     : https://prove2.me/theorems/3e2fe8b1-8f17-5063-b7a8-7ca33b3f5b65
-- title:
--   Basic: det mem Ov
-- statement:
--   The Basic construction uses the det mem Ov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenKGLInvEntries.lean#L88-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenKGLInvEntries.lean#L88-L95

import Mathlib
import Definitions.hex_39.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocPoly
import Definitions.hex_8d.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_SmoothRepresentationsGL_ExistsCombComb
import Definitions.hex_af.hex_10.Def_GroundTheory_AutomorphicForms_MacdonaldWhittakerHecke
import Definitions.hex_ab.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClopenKGLInvEntries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix GroundTheory.Automorphic UpperTheory.V.Af
open GlobalTheory.CuspRep (GA Af Ad pFin pLoc)
open GlobalTheory GlobalTheory.HenQ GlobalTheory.HenQ.Basic
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.HenQ.Basic.det_mem_Ov (w : HeightOneSpectrum (𝓞 K)) (M : Matrix (Fin n) (Fin n) (w.adicCompletion K))
    (h : ∀ i j, M i j ∈ Formalism.UG.Ov K w) : M.det ∈ Formalism.UG.Ov K w := by sorry
