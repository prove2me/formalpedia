-- Prove2me | Theorems.hex_2f.hex_07.Thm_GlobalTheory_PairDual_form_mem_conjI_inv_mul_diffE_inv
-- name    : GlobalTheory.PairDual.form_mem_conjI_inv_mul_diffE_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:15:14.063366+00:00
-- url     : https://prove2.me/theorems/2f07ec6a-f144-512f-9eca-a0f0d194fec4
-- title:
--   Pair Dual: form mem conj I inv mul diff E inv
-- statement:
--   The Pair Dual construction uses the form mem conj I inv mul diff E inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneFormMemInverseDifferent.lean#L54-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneFormMemInverseDifferent.lean#L54-L106

import Mathlib
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_09.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_MemConfTOfDetNeZero
import Definitions.hex_89.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneFormMemInverseDifferent
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
open scoped TensorProduct NNReal Matrix nonZeroDivisors
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
open scoped GlobalTheory.VacAny
open GlobalTheory GlobalTheory.PairDual
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.PairDual.form_mem_conjI_inv_mul_diffE_inv (σ : E →ₐ[F] E) (B : Base F E)
    {d d₁ r s j₀ j₁ : ℕ} (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁)
    (hA : Plane.IsAdapted σ B H' W W₁ j₀ j₁) (hS : Spc.IsSkew σ B W r s) :
    ∀ y ∈ W.L, form σ W.J y H'.x ∈ (conjI σ H'.𝔟)⁻¹ * (diffE E)⁻¹ := by sorry
