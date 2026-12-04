-- Prove2me | Theorems.hex_02.hex_8b.Thm_GlobalTheory_PlaceComp_IntLocal_exists_coeff
-- name    : GlobalTheory.PlaceComp.IntLocal.exists_coeff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T09:13:56.86151+00:00
-- url     : https://prove2.me/theorems/028be981-38d4-5260-91b4-ab8ddc1d170a
-- title:
--   Int Local: exists coeff
-- statement:
--   The Int Local construction uses the exists coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemIntegralFiniteAdelesTensorIffLocalOrders.lean#L39-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/MemIntegralFiniteAdelesTensorIffLocalOrders.lean#L39-L65

import Mathlib
import Definitions.hex_b8.hex_15.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIdemOfAlgebraMap
import Definitions.hex_c4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MemIntegralFiniteAdelesTensorIffLocalOrders
import Theorems.hex_ad.hex_88.Thm_GlobalTheory_LatticeLocalGlobal_exists_coeff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField GlobalTheory.PlaceComp
open scoped TensorProduct Matrix
open GlobalTheory GlobalTheory.PlaceComp GlobalTheory.PlaceComp.IntLocal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField E]

theorem GlobalTheory.PlaceComp.IntLocal.exists_coeff {k : ℕ} (x : Fin k → 𝓞 E)
    (hx : ∀ w : 𝓞 E, ∃ n : Fin k → ℤ, w = ∑ j, n j • x j) (v : HeightOneSpectrum (𝓞 F))
    (y : Fv F v ⊗[F] E) (hy : y ∈ ordAt E v) :
    ∃ a : Fin k → Fv F v, (∀ j, a j ∈ v.adicCompletionIntegers F) ∧
      y = ∑ j, a j ⊗ₜ[F] (x j : E) := by sorry
