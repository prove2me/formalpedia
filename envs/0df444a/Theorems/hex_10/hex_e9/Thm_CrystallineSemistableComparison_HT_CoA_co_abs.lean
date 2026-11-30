-- Prove2me | Theorems.hex_10.hex_e9.Thm_CrystallineSemistableComparison_HT_CoA_co_abs
-- name    : CrystallineSemistableComparison.HT.CoA.co_abs
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T19:12:57.014165+00:00
-- url     : https://prove2.me/theorems/10e9f0a4-a899-5838-9d1b-da86cf7d3b81
-- title:
--   Co A: co abs
-- statement:
--   The Co A construction uses the co abs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/OneTmul.lean#L42-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/OneTmul.lean#L42-L106

import Mathlib
import Definitions.hex_b1.hex_5e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_CapOComp
import Definitions.hex_70.hex_64.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_OneTmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open TensorProduct
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.CoA
open Pb
variable {K B E : Type} [Field K] [CommRing B] [Algebra K B] [CommRing E] (θ : B →+* E)

theorem CrystallineSemistableComparison.HT.CoA.co_abs {W : Type 1} [AddCommGroup W] [Module B W] {m r : ℕ} (hr : r < m) (N : Fin m → Type) [∀ i, AddCommGroup (N i)]
    [∀ i, Module K (N i)] (M : Fin m → Type 1) [∀ i, AddCommGroup (M i)] [∀ i, Module K (M i)] (H : ℕ → Type 1)
    [∀ a, AddCommGroup (H a)] [∀ a, Module K (H a)] (μ : ∀ a, H a → W) (f : ∀ i, N i → M i → W) (hT : Tens K f)
    (R : ∀ i : Fin m, N i → B → Prop) (lam : ∀ i, N i →+ E) (hl : ∀ i (k : K) n, lam i (k • n) = θ (algebraMap K B k) * lam i n)
    (h1 : ∀ i n, ∃ b, R i n b) (h2 : ∀ i b, ∃ n, R i n b) (h3 : ∀ i n b, R i n b → lam i n = θ b)
    (hz : ∀ i : Fin m, r < i → Subsingleton (M i)) (e : ∀ a, a ≤ r → H a ≃ₗ[K] M ⟨r - a, by omega⟩)
    (he : ∀ a (ha : a ≤ r) n b y, R _ n b → f _ n (e a ha y) = b • μ a y) :
    (∀ P : W → Prop, P 0 → (∀ x y, P x → P y → P (x + y)) → (∀ a ≤ r, ∀ (b : B) y, P (b • μ a y)) → ∀ w, P w) ∧
    ∃ co : W →+ ∀ a, Module.Dual K (H a) →+ E, (∀ a ≤ r, ∀ (b : B) y φ, co (b • μ a y) a φ = θ b * θ (algebraMap K B (φ y))) ∧
      (∀ a' ≤ r, ∀ a, a ≠ a' → ∀ (b : B) y, co (b • μ a' y) a = 0) ∧ ∀ a, r < a → ∀ w, co w a = 0 := by sorry
