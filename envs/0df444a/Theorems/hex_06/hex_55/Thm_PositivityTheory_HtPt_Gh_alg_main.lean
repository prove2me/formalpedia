-- Prove2me | Theorems.hex_06.hex_55.Thm_PositivityTheory_HtPt_Gh_alg_main
-- name    : PositivityTheory.HtPt.Gh.alg_main
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T02:23:59.729051+00:00
-- url     : https://prove2.me/theorems/0655bf24-d268-4e26-9330-a2c7941afff3
-- title:
--   Gh: alg main
-- statement:
--   The Gh construction uses the alg main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GhModelAlg.lean#L75-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GhModelAlg.lean#L75-L216

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_cb.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModelAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gh
open Module NumberField GlobalTheory.CompanionTheory.Ar

theorem PositivityTheory.HtPt.Gh.alg_main {E : Type} [Field E] [NumberField E] {Ω C R A A' : Type} [Field Ω] [Field C] [CharZero C]
    [CommRing R] [Algebra R C] [CommRing A] [CommRing A'] {Li EC : Type} [AddCommGroup Li] [Module Ω Li]
    [AddCommGroup EC] [Module C EC] [Module R EC] [IsScalarTower R C EC]
    (k : A →+* A') (g : A' →+* Ω) (hg : Function.Injective g) (ψ : A' →+* C) (φ : A →+* R)
    (hψ : ∀ a, ψ (k a) = algebraMap R C (φ a)) {n : ℕ} (β : Basis (Fin n) Ω Li) (γ : Basis (Fin n) C EC)
    (Val : Li → EC → Prop)
    (hVal : ∀ e x, Val e x ↔ ∃ c : Fin n → A', e = ∑ i, g (c i) • β i ∧ x = ∑ i, ψ (c i) • γ i)
    (ρ : 𝓞 E →+* Module.End Ω Li) (ρC : 𝓞 E →+* Module.End C EC) (χ : 𝓞 E →+* Ω) (σ : 𝓞 E →+* R)
    (hχ : ∀ a, ∃ s, g (k s) = χ a ∧ φ s = σ a) (hact : ∀ a e x, Val e x → Val (ρ a e) (ρC a x))
    (L W : Set Li) {r : ℕ} (w : Fin r → Module.Dual Ω Li) (f : Fin r → Li) (hβ : ∀ i, β i ∈ L)
    (hwL : ∀ j, ∀ e ∈ L, ∃ a, g (k a) = w j e) (hf : ∀ j, f j ∈ W)
    (hW : ∀ e ∈ W, e ∈ GlobalTheory.CompanionTheory.Ar.eigSp ρ χ ∧ ∀ j, ∃ a, g (k a) = w j e)
    (hexp : ∀ e ∈ GlobalTheory.CompanionTheory.Ar.eigSp ρ χ, e = ∑ j, w j e • f j) (hfv : ∀ j, ∃ x, Val (f j) x)
    (κ : Ω) (κz : R) (hκ : ∃ s, g (k s) = κ ∧ φ s = κz) (hκW : ∀ e ∈ W, κ • e ∈ L) :
    Submodule.span R {x | ∃ e ∈ L, Val e x} ⊓ (GlobalTheory.CompanionTheory.Ar.eigSp ρC ((algebraMap R C).comp σ)).restrictScalars R ≤
        Submodule.span R {x | ∃ e ∈ W, Val e x} ∧
      (∀ x ∈ Submodule.span R {x | ∃ e ∈ W, Val e x}, κz • x ∈ Submodule.span R {x | ∃ e ∈ L, Val e x} ⊓
        (GlobalTheory.CompanionTheory.Ar.eigSp ρC ((algebraMap R C).comp σ)).restrictScalars R) ∧
      (Submodule.span R {x | ∃ e ∈ W, Val e x}).FG := by sorry
