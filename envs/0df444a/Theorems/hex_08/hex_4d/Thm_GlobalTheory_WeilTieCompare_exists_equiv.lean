-- Prove2me | Theorems.hex_08.hex_4d.Thm_GlobalTheory_WeilTieCompare_exists_equiv
-- name    : GlobalTheory.WeilTieCompare.exists_equiv
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T17:08:09.134822+00:00
-- url     : https://prove2.me/theorems/084dd474-7dbe-5741-8ebd-ae407d6e2495
-- title:
--   Weil Tie Compare: exists equiv
-- statement:
--   The Weil Tie Compare construction uses the exists equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OffCharsSeparates.lean#L180-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/OffCharsSeparates.lean#L180-L189

import Mathlib
import Definitions.hex_d6.hex_75.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ThetaContinuous
import Definitions.hex_08.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OffCharsSeparates
import Theorems.hex_55.hex_1b.Thm_Formalism_LogVandermondeBounds_product_first_zeroth_parts_exists_equiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke
open scoped TensorProduct
open GlobalTheory GlobalTheory.WeilTieCompare
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {X : ThetaX D} {T : ThetaTied D X}

theorem GlobalTheory.WeilTieCompare.exists_equiv {A B V W : HSp D} {κ : WA A B ≃+ WA V W} {σ} (hκ : IsChange κ σ) {ψ : AddChar (AF D.host.F) ℂ}
    (hψ : Continuous ψ) {S : Type} [AddCommGroup S] [Module ℂ S] (ev : S →ₗ[ℂ] (WA V W → ℂ)) (hi : Function.Injective ev)
    (hr : Set.range ev = {f | IsThetaFun ψ V W f}) : ∃ E : S ≃ₗ[ℂ] HeisenbergWeilMatrices.Theta ψ A B, ∀ Φ, ev Φ ∘ κ = E Φ := by sorry
