-- Prove2me | Theorems.hex_0b.hex_a6.Thm_GlobalTheory_HodgeCoh_cohOn_pull_pull
-- name    : GlobalTheory.HodgeCoh.cohOn_pull_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T16:47:57.416153+00:00
-- url     : https://prove2.me/theorems/0ba67713-0c84-5162-b877-d38483eb1e35
-- title:
--   Hodge Coh: coh On pull pull
-- statement:
--   The Hodge Coh construction uses the coh On pull pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L159-L172
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/FormResFormPullFormPull.lean#L159-L172

import Mathlib
import Definitions.hex_bf.hex_49.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_OmegaPullOmegaTraceOfSecTraceOne
import Definitions.hex_30.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_HodgePullHodgePull
import Definitions.hex_41.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_FormResFormPullFormPull
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Opposite ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HodgeCoh GlobalTheory.CechDR
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HodgeCoh

theorem GlobalTheory.HodgeCoh.cohOn_pull_pull {X Y Z : Scheme.{0}} {R : Type} [CommRing R] [Algebra R Γ(X, ⊤)]
    [Algebra R Γ(Y, ⊤)] [Algebra R Γ(Z, ⊤)] {b : Y ⟶ X} {a : Z ⟶ Y}
    (hb : ∀ r, b.appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Y, ⊤) (RingHom.id R r))
    (ha : ∀ r, a.appTop (algebraMap R Γ(Y, ⊤) r) = algebraMap R Γ(Z, ⊤) (RingHom.id R r))
    (hab : ∀ r, (a ≫ b).appTop (algebraMap R Γ(X, ⊤) r) = algebraMap R Γ(Z, ⊤) (RingHom.id R r))
    {F : X.Modules} {G : Y.Modules} {H : Z.Modules} (φ : F ⟶ (Scheme.Modules.pushforward b).obj G)
    (ψ : G ⟶ (Scheme.Modules.pushforward a).obj H) {V : X.Opens} {W : Y.Opens} {T : Z.Opens}
    (h₁ : W ≤ b ⁻¹ᵁ V) (h₂ : T ≤ a ⁻¹ᵁ W) (h : T ≤ (a ≫ b) ⁻¹ᵁ V) (n : ℕ) (x : cohOn F V n) :
    cohOn.pull ha ψ h₂ n (cohOn.pull hb φ h₁ n x) =
      cohOn.pull hab (φ ≫ (Scheme.Modules.pushforward b).map ψ ≫
        (Scheme.Modules.pushforwardComp a b).hom.app H) h n x := by sorry
