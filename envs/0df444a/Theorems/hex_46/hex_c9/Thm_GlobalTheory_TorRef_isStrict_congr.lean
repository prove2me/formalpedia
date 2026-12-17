-- Prove2me | Theorems.hex_46.hex_c9.Thm_GlobalTheory_TorRef_isStrict_congr
-- name    : GlobalTheory.TorRef.isStrict_congr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T03:48:46.370019+00:00
-- url     : https://prove2.me/theorems/46c915c5-18c2-5080-b7a2-9567cece8ce7
-- title:
--   Tor Ref: is Strict congr
-- statement:
--   The Tor Ref construction uses the is Strict congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RefinementHolds.lean#L31-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/RefinementHolds.lean#L31-L37

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_d8.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineInvariantFan
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_99.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RefinementHolds
import Theorems.hex_4f.hex_b6.Thm_GlobalTheory_PolFan_CarDim_Tw_TwEval_evalZ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ShFam
open GlobalTheory GlobalTheory.TorRef
variable {O : Type} [CommRing O]
variable (φ : InvFun O) {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
variable {φ}

theorem GlobalTheory.TorRef.isStrict_congr (bar : O → O) {φ₁ φ₂ : InvFun O} {m : ℕ} {γ : Fin m → LinearMap.BilinForm ℤ X}
    (he : ∀ β ∈ balForms bar X, (∀ y, 0 ≤ β y y) → φ₁.evalZ β = φ₂.evalZ β)
    (hm : ∀ i, γ i ∈ balForms bar X) (hn : ∀ i y, 0 ≤ γ i y y) (h : GlobalTheory.PolFan.IsStrict bar φ₁ γ) : GlobalTheory.PolFan.IsStrict bar φ₂ γ := by sorry
