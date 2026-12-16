-- Prove2me | Theorems.hex_45.hex_79.Thm_GlobalTheory_PolFan_OrbMark_exists_semilinear_pull_of_evalZ_eq_one
-- name    : GlobalTheory.PolFan.OrbMark.exists_semilinear_pull_of_evalZ_eq_one
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:07:34.124436+00:00
-- url     : https://prove2.me/theorems/45793d81-5235-52f9-a3cc-2915dbba604c
-- title:
--   Orb Mark: exists semilinear pull of eval Z eq one
-- statement:
--   The Orb Mark construction uses the exists semilinear pull of eval Z eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSemilinearPullbackOfMarkedOrbitIndicator.lean#L9-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSemilinearPullbackOfMarkedOrbitIndicator.lean#L9-L75

import Mathlib
import Definitions.hex_3e.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqZeroOfIsOrbFormConst
import Definitions.hex_df.hex_43.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemilinearPullbackOfMarkedOrbitIndicator
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.OrbMark

theorem GlobalTheory.PolFan.OrbMark.exists_semilinear_pull_of_evalZ_eq_one : ∀ {O : Type} [CommRing O] (w0 : O) {X₀ : Type} [AddCommGroup X₀] [Module O X₀] (v : LinearMap.BilinForm ℤ X₀)
  {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X] (β : LinearMap.BilinForm ℤ X), (OrbMark.orbFun O w0 v).evalZ β = 1 →
  ∃ (τ : O ≃+* O) (f : X →+ X₀ ⧸ (CarDim.orad v : Submodule O X₀)), τ w0 = w0 ∧ Function.Surjective f ∧
    (∀ (a : O) (x : X), f (a • x) = τ a • f x) ∧
    ∀ (x y : X) (x₀ y₀ : X₀), Submodule.Quotient.mk x₀ = f x → Submodule.Quotient.mk y₀ = f y → β x y = v x₀ y₀ := by sorry
