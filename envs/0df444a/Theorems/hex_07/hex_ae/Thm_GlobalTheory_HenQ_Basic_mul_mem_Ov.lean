-- Prove2me | Theorems.hex_07.hex_ae.Thm_GlobalTheory_HenQ_Basic_mul_mem_Ov
-- name    : GlobalTheory.HenQ.Basic.mul_mem_Ov
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:41:19.202156+00:00
-- url     : https://prove2.me/theorems/07ae4074-6304-54c5-864b-5185243db927
-- title:
--   Basic: mul mem Ov
-- statement:
--   The Basic construction uses the mul mem Ov property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenKGLInvEntries.lean#L97-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsClopenKGLInvEntries.lean#L97-L101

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

theorem GlobalTheory.HenQ.Basic.mul_mem_Ov (w : HeightOneSpectrum (𝓞 K)) (M N : Matrix (Fin n) (Fin n) (w.adicCompletion K))
    (hM : ∀ i j, M i j ∈ Formalism.UG.Ov K w) (hN : ∀ i j, N i j ∈ Formalism.UG.Ov K w) :
    ∀ i j, (M * N) i j ∈ Formalism.UG.Ov K w := by sorry
