-- Prove2me | Theorems.hex_3e.hex_eb.Thm_GlobalTheory_SplitPairNondegF_exists_detect
-- name    : GlobalTheory.SplitPairNondegF.exists_detect
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:15:00.897033+00:00
-- url     : https://prove2.me/theorems/3eebc51b-2c8e-5b77-9feb-4113a4862c5e
-- title:
--   Split Pair Nondeg F: exists detect
-- statement:
--   The Split Pair Nondeg F construction uses the exists detect property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SigmaSigmaOfCm.lean#L64-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SigmaSigmaOfCm.lean#L64-L99

import Mathlib
import Definitions.hex_5f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNsmulFix
import Definitions.hex_20.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntAFSmulMemLatOF
import Definitions.hex_de.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfTraceMul
import Definitions.hex_59.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SigmaSigmaOfCm
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.IndefR.DatumF
open MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.SplitPairNondegF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {nS nT : ℕ} {JS : Matrix (Fin nS) (Fin nS) E} {JT : Matrix (Fin nT) (Fin nT) E}

theorem GlobalTheory.SplitPairNondegF.exists_detect (hσ : ∀ x, σ (σ x) = x) {ψ : AddChar (AF F) ℂ} (hψ : IsStd ψ) (hS : IsHermND σ JS)
    (hT : IsHermND σ JT) {ξ₀ : E} (hξ0 : ξ₀ ≠ 0) (hξ : σ ξ₀ = -ξ₀) {e : AEF F E} (he : IsSplitIdemF σ e)
    {y : WOF F E nS nT} (hyY : ∀ i j, cAF σ e * y i j = y i j) (hy : y ≠ 0) :
    ∃ g : WOF F E nS nT, (∀ i j, e * g i j = g i j) ∧
      ψ (symplOHF σ JS JT ξ₀ g y - symplOHF σ JS JT ξ₀ y g) ≠ 1 := by sorry
