-- Prove2me | Theorems.hex_2f.hex_75.Thm_GlobalTheory_UAut_conj_mem_unipFlag
-- name    : GlobalTheory.UAut.conj_mem_unipFlag
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T09:19:58.355879+00:00
-- url     : https://prove2.me/theorems/2f752285-c4b8-5bd7-8010-f3f8365b9e9f
-- title:
--   UAut: conj mem unip Flag
-- statement:
--   The UAut construction uses the conj mem unip Flag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LocallyCompactUnipFlag.lean#L367-L405
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/LocallyCompactUnipFlag.lean#L367-L405

import Mathlib
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_0f.hex_27.Def_Development_AbelianVarietyTheory_Definitions_Divisors_LocallyCompactUnipFlag
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.Mem.UnipCocompact
open Formalism.UG (cT cT_mul cT_one)
open scoped TensorProduct
open GlobalTheory GlobalTheory.UAut
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ}
variable {σ J}
variable (hJ : IsHermND σ J)
include hJ
variable (hσ : ∀ x, σ (σ x) = x)
include hσ
variable {C : Matrix (Fin n) (Fin r) E} (hC : IsIsoCols σ J C) (d : Fin r → ℕ)
include hC

theorem GlobalTheory.UAut.conj_mem_unipFlag {p u : GAd σ J} (hp : p ∈ parFlag σ J C d) (hu : u ∈ unipFlag σ J C d) :
    p * u * p⁻¹ ∈ unipFlag σ J C d := by sorry
