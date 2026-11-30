-- Prove2me | Theorems.hex_31.hex_33.Thm_CrystallineSemistableComparison_Inj_cup_fil
-- name    : CrystallineSemistableComparison.Inj.cup_fil
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T00:27:11.317811+00:00
-- url     : https://prove2.me/theorems/31335c89-d93e-4ecf-bbe5-255bd8d65235
-- title:
--   Inj: cup fil
-- statement:
--   The Inj construction uses the cup fil property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdmissibleMinors/ConnAbs.lean#L9-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/BocksteinBaseChange/AdmissibleMinors/ConnAbs.lean#L9-L40

import Mathlib
import Definitions.hex_7d.hex_ef.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdmissibleMinors_ConnAbs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.Inj

theorem CrystallineSemistableComparison.Inj.cup_fil {K B : Type*} [Field K] [CommRing B] (P : Subring B) (t : B) (ht : t ∈ P) (o : K →+* B)
    (ho : ∀ k, o k ∈ P) {H1 H2 H3 : Type*} [AddCommGroup H1] [Module K H1] [AddCommGroup H2] [Module K H2]
    [AddCommGroup H3] [Module K H3] (F1 : ℕ → Set H1) (F2 : ℕ → Set H2) (F3 : ℕ → Set H3)
    (cup : H1 →ₗ[K] H2 →ₗ[K] H3) (hcup : ∀ r s, ∀ x ∈ F1 r, ∀ y ∈ F2 s, cup x y ∈ F3 (r + s))
    (d : ℕ) (hd : ∀ e, d < e → ∀ x ∈ F3 e, x = 0)
    {m m' : ℕ} (b : Module.Basis (Fin m) K H1) (w : Fin m → ℕ)
    (hb : ∀ s, b s ∈ F1 (w s) ∧ ∀ x ∈ F1 (w s + 1), b.coord s x = 0)
    (b' : Module.Basis (Fin m') K H2) (w' : Fin m' → ℕ)
    (hb' : ∀ s, b' s ∈ F2 (w' s) ∧ ∀ x ∈ F2 (w' s + 1), b'.coord s x = 0)
    (C1 : Module.Dual K H1 → B) (hC1 : ∀ r φ, (∀ x ∈ F1 (r + 1), φ x = 0) → t ^ r * C1 φ ∈ P)
    (C2 : Module.Dual K H2 → B) (hC2 : ∀ r φ, (∀ x ∈ F2 (r + 1), φ x = 0) → t ^ r * C2 φ ∈ P)
    (φ : Module.Dual K H3) :
    t ^ d * ∑ s, ∑ s', C1 (b.coord s) * C2 (b'.coord s') * o (φ (cup (b s) (b' s'))) ∈ P := by sorry
