-- Prove2me | Theorems.hex_39.hex_d7.Thm_GlobalTheory_Mem_Col2_IdxEx_prCat_le_GLint
-- name    : GlobalTheory.Mem.Col2.IdxEx.prCat_le_GLint
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:01:23.964452+00:00
-- url     : https://prove2.me/theorems/39d720ae-2259-5403-9216-bdbca3394bc8
-- title:
--   Idx Ex: pr Cat le GLint
-- statement:
--   The Idx Ex construction uses the pr Cat le GLint property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProjConjLevelLeIntegralGLAtTypePrime.lean#L18-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ProjConjLevelLeIntegralGLAtTypePrime.lean#L18-L37

import Mathlib
import Definitions.hex_8c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAdmissibleIntegralBasisChangeOne
import Definitions.hex_7f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ProjConjLevelLeIntegralGLAtTypePrime
import Theorems.hex_15.hex_49.Thm_GlobalTheory_Proof_parahoric_le_integral_gl_prCat_le_GLint

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV GlobalTheory.QNormal GlobalTheory.Mem.Col2.IdxEx
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.IdxEx

theorem GlobalTheory.Mem.Col2.IdxEx.prCat_le_GLint : ∀ (X : Fields) (Pr : Primes X) (R : Ranks) (sharp : Bool) (j : ℕ) (P : HeightOneSpectrum (𝓞 X.E)), P ∈ Pr.vGs → ∀ h ∈ stabL X.E _ (lamYat (Pr := Pr) (R := R) j P), prCat (Pr := Pr) sharp j P h ≤ GLint X.E (R.N j) P := by sorry
