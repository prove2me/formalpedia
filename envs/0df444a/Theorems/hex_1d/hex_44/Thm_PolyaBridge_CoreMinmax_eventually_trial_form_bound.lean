-- Prove2me | Theorems.hex_1d.hex_44.Thm_PolyaBridge_CoreMinmax_eventually_trial_form_bound
-- name    : PolyaBridge.CoreMinmax.eventually_trial_form_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-29T20:05:29.063637+00:00
-- url     : https://prove2.me/theorems/1d446936-8cc5-53e7-82a8-052984184c86
-- title:
--   Core Minmax: eventually trial form bound
-- statement:
--   The Core Minmax construction uses the eventually trial form bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5305-L5358
-- source:
--   https://github.com/QuanyuTang/polya-dirichlet-simply-connected-formalization-Palomar-version/blob/ba3690bfd48618cf48da07fa4555382bd9852ff3/RequestProject/MainSpectral.lean#L5305-L5358

module
public import Definitions.hex_fc.hex_8b.Def_RequestProject_MainMiddle
public import Definitions.hex_ba.hex_0c.Def_RequestProject_MainSpectral
set_option autoImplicit true
@[expose] public section
public section
noncomputable section
noncomputable section
noncomputable section
open scoped Topology
open PolyaBridge PolyaBridge.CoreMinmax
open Set Filter Topology
open scoped InnerProductSpace
variable {V H : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]

theorem PolyaBridge.CoreMinmax.eventually_trial_form_bound (B : V →L[ℝ] V →L[ℝ] ℝ)
    (J : V →L[ℝ] H) (hJ : Function.Injective J) {n : ℕ}
    (u : Fin n → V) (hu : LinearIndependent ℝ u) {A C : ℝ} (hAC : A < C)
    (hA : ∀ c : Fin n → ℝ,
      B (synthesis u c) (synthesis u c) ≤ A * ‖J (synthesis u c)‖ ^ 2) :
    ∀ᶠ v : Fin n → V in 𝓝 u, ∀ c : Fin n → ℝ,
      B (synthesis v c) (synthesis v c) ≤ C * ‖J (synthesis v c)‖ ^ 2 := by sorry
