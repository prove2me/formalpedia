-- Prove2me | Theorems.hex_29.hex_89.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_multiplier_congr_one_of_mem
-- name    : Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.multiplier_congr_one_of_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T12:43:32.567992+00:00
-- url     : https://prove2.me/theorems/2989c483-2795-5b52-b1a7-d035e2c21ccb
-- title:
--   Local Lattice Bases: multiplier congr one of mem
-- statement:
--   The Local Lattice Bases construction uses the multiplier congr one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/EqOneOfCoprimeTorsionTwoPrimes.lean#L321-L346
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL6/EqOneOfCoprimeTorsionTwoPrimes.lean#L321-L346

import Definitions.hex_d2.hex_21.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_Statement
import Definitions.hex_64.hex_6c.Def_Formalism_LocalToGlobal_GroupLattices_TrivialTransfer_OneAddPowOfSq
import Definitions.hex_dd.hex_c5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_EqOneOfCoprimeTorsionTwoPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {T f : ℕ} {bad : Set (HeightOneSpectrum (𝓞 F))}
  {gp : Fin 2 → ℕ}

theorem Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.multiplier_congr_one_of_mem (S : StepLevel F E σ J T f bad) (hT : T.Prime) (v : HeightOneSpectrum (𝓞 F))
    (hv : (T : 𝓞 F) ∈ v.asIdeal) {k : ℤ} {δ : UPts σ J (FiniteAdeleRing (𝓞 F) F)} (h : IsDia S v hv k δ)
    (hU : δ.1 ∈ S.U) : (T : ℤ) ∣ k - 1 := by sorry
