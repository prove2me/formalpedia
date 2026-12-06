-- Prove2me | Theorems.hex_09.hex_49.Thm_GlobalTheory_FinTransl_dop_transl
-- name    : GlobalTheory.FinTransl.dop_transl
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:22:21.441771+00:00
-- url     : https://prove2.me/theorems/09493948-9ca9-5886-99ab-91cdc282ed17
-- title:
--   Fin Transl: dop transl
-- statement:
--   The Fin Transl construction uses the dop transl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFiniteTranslate.lean#L40-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicFiniteTranslate.lean#L40-L45

import Mathlib
import Definitions.hex_2f.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Gl2LocalToAdelicEmbedding
import Definitions.hex_c0.hex_2a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MemSpanCentreTranslates_a7dade5361c99a1c
import Definitions.hex_37.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicFiniteTranslate
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.IdTorus GlobalTheory.GLTwoHecke
open GlobalTheory.Doubling (absE)
open GlobalTheory.UAut (IsMaxCpt)
open GlobalTheory.StdPar
noncomputable section
open GlobalTheory GlobalTheory.FinTransl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.FinTransl.dop_transl {z : List (ℝ → GAd σ J) →₀ ℂ} (hz : GlobalTheory.UAut.IsCentral σ J z) {e : GAd σ J} (he : e ∈ finPts σ J)
    (f : GAd σ J → ℂ) : GlobalTheory.UAut.dop z (fun y => f (y * e)) = fun y => GlobalTheory.UAut.dop z f (y * e) := by sorry
