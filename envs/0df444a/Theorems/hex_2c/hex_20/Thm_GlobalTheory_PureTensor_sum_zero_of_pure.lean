-- Prove2me | Theorems.hex_2c.hex_20.Thm_GlobalTheory_PureTensor_sum_zero_of_pure
-- name    : GlobalTheory.PureTensor.sum_zero_of_pure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:51:56.269559+00:00
-- url     : https://prove2.me/theorems/2c20a7ac-d4b7-55e8-96f2-b647b7d2e183
-- title:
--   Pure Tensor: sum zero of pure
-- statement:
--   The Pure Tensor construction uses the sum zero of pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumMultilinearVacuumOutside.lean#L81-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SumMultilinearVacuumOutside.lean#L81-L150

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_21.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMaxThOne
import Definitions.hex_8f.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SumMultilinearVacuumOutside
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.PureTensor.sum_zero_of_pure {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} {n d : ℕ} {Y : Spc F E n} {W : Spc F E d} (M : Model σ Y W) (ψ : AddChar (AF F) ℂ)
    (hM : M.IsGood ψ) (T : Finset (Pl F)) {m : ℕ} (f : Fin m → SInf F (Fin n × Fin d))
    (φ : Fin m → ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ) (hT : ∀ j, ∀ v ∉ T, φ j v = M.vac v)
    (hsum : ∑ j, pure (f j) (φ j) = 0)
    (y : Fin n × Fin d → mixedEmbedding.mixedSpace F) (z : ∀ v : Pl F, Fin n × Fin d → Fv F v) :
    ∑ j, f j y * ∏ v ∈ T, φ j v (z v) = 0 := by sorry
