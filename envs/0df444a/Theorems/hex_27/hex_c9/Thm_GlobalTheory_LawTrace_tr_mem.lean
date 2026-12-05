-- Prove2me | Theorems.hex_27.hex_c9.Thm_GlobalTheory_LawTrace_tr_mem
-- name    : GlobalTheory.LawTrace.tr_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T10:39:18.928292+00:00
-- url     : https://prove2.me/theorems/27c9d118-96de-581b-9a7a-1a78da53bc62
-- title:
--   Law Trace: tr mem
-- statement:
--   The Law Trace construction uses the tr mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SupportTermSubset.lean#L88-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/SupportTermSubset.lean#L88-L94

import Mathlib
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_AdmissibleEmptyOfGood
import Definitions.hex_6d.hex_65.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SupportTermSubset
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR
open GlobalTheory GlobalTheory.LawTrace
variable {G Γ W : Type} [Group G] [Group Γ] [AddCommGroup W] [Module ℂ W]
  (ι : Γ →* G) (ρ : Γ →* Module.End ℂ W) (J : Subgroup G) (χ : J →* ℂˣ)
variable {ι ρ J χ}

theorem GlobalTheory.LawTrace.tr_mem {R : Type} [Semiring R] [Module R W] {y : G} (hf : Finite (Bridge.stab ι J y)) (P : W) (x : G)
    (M : Submodule R W) (hM : ∀ γ, (ι γ * y)⁻¹ * x ∈ J → term ι ρ J χ y x P γ ∈ M) : tr ι ρ J χ y P x ∈ M := by sorry
