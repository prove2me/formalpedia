-- Prove2me | Theorems.hex_15.hex_01.Thm_GlobalTheory_PureTensor_tensor_eq_zero
-- name    : GlobalTheory.PureTensor.tensor_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:52:24.900988+00:00
-- url     : https://prove2.me/theorems/1501aac3-e2e0-53aa-8686-564f4a76cac6
-- title:
--   Pure Tensor: tensor eq zero
-- statement:
--   The Pure Tensor construction uses the tensor eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumMultilinearVacuumOutside.lean#L50-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumMultilinearVacuumOutside.lean#L50-L79

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_8f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMultilinearVacuumOutside
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.PureTensor

theorem GlobalTheory.PureTensor.tensor_eq_zero {ι Y V P₀ : Type} {X : ι → Type} {P : ι → Type}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup P₀] [Module ℂ P₀] [∀ v, AddCommGroup (P v)] [∀ v, Module ℂ (P v)]
    (ev : Y → V →ₗ[ℂ] ℂ) (hev : ∀ g : V, (∀ y, ev y g = 0) → g = 0) (T : Finset ι) {m : ℕ}
    (f : Fin m → V) (φ : Fin m → ∀ v, X v → ℂ)
    (h : ∀ (L : ∀ v, (X v → ℂ) →ₗ[ℂ] ℂ) y, ∑ j, ev y (f j) * ∏ v ∈ T, L v (φ j v) = 0)
    (q₀ : V →ₗ[ℂ] P₀) (q : ∀ v, (X v → ℂ) →ₗ[ℂ] P v) :
    ∑ j, q₀ (f j) ⊗ₜ[ℂ] PiTensorProduct.tprod ℂ (fun v : T => q v (φ j v)) = 0 := by sorry
