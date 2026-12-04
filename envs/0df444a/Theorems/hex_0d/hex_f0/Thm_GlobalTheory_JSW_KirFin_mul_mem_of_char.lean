-- Prove2me | Theorems.hex_0d.hex_f0.Thm_GlobalTheory_JSW_KirFin_mul_mem_of_char
-- name    : GlobalTheory.JSW.KirFin.mul_mem_of_char
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T17:53:37.374883+00:00
-- url     : https://prove2.me/theorems/0df01954-f4a7-5fc3-a3d5-9f52fbf0e42b
-- title:
--   Kir Fin: mul mem of char
-- statement:
--   The Kir Fin construction uses the mul mem of char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqOnMirabolicFin.lean#L67-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEqOnMirabolicFin.lean#L67-L125

import Mathlib
import Definitions.hex_ba.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemMspan
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_49.hex_11.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEqOnMirabolicFin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology GlobalTheory.SmGL GlobalTheory.Whittaker
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.KirFin
variable {F : Type} [NormedField F]

theorem GlobalTheory.JSW.KirFin.mul_mem_of_char [ProperSpace F] {ψ : AddChar F ℂ} (hψ : IsLocallyConstant ψ) (hψ1 : ψ ≠ 1) {X ι : Type}
    [Fintype ι] (r : X → ι → F) (𝒱 : Submodule ℂ (X → ℂ))
    (h𝒱 : ∀ V ∈ 𝒱, ∀ x : ι → F, (fun h => ψ (r h ⬝ᵥ x) * V h) ∈ 𝒱) {V : X → ℂ} (hV : V ∈ 𝒱)
    (hL : ∀ᶠ x in 𝓝 (0 : ι → F), ∀ h, ψ (r h ⬝ᵥ x) * V h = V h) {φ : (ι → F) → ℂ} (hφ : IsLocallyConstant φ) :
    (fun h => φ (r h) * V h) ∈ 𝒱 := by sorry
