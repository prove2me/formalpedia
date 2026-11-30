-- Prove2me | Theorems.hex_3a.hex_5e.Thm_CrystallineSemistableComparison_HT_H2_ACo_cup
-- name    : CrystallineSemistableComparison.HT.H2.ACo.cup
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T00:26:48.262106+00:00
-- url     : https://prove2.me/theorems/3a5e59e0-61a5-40f6-9a0c-a1533df3d313
-- title:
--   ACo: cup
-- statement:
--   The ACo construction uses the cup property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/Same.lean#L43-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/EtaleCohomologyComparison/HodgeTateResidues/Same.lean#L43-L100

import Mathlib
import Definitions.hex_da.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_Same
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
open Module
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.H2
variable {K B B' E : Type} [Field K] [CommRing B] [CommRing B'] [CommRing E] [Algebra K B] [Algebra K B']
  {V V' V'' : ℕ → Type 1} [∀ a, AddCommGroup (V a)] [∀ a, Module K (V a)] [∀ a, AddCommGroup (V' a)] [∀ a, Module K (V' a)]
  [∀ a, AddCommGroup (V'' a)] [∀ a, Module K (V'' a)]
  {W : Type 1} [AddCommGroup W] [Module B W]

theorem CrystallineSemistableComparison.HT.H2.ACo.cup {W' W'' : Type 1} [AddCommGroup W'] [Module B W'] [AddCommGroup W''] [Module B W''] {θ : B →+* E}
    {μ : ∀ a, V a →ₛₗ[algebraMap K B] W} {μ' : ∀ a, V' a →ₛₗ[algebraMap K B] W'} {μ'' : ∀ a, V'' a →ₛₗ[algebraMap K B] W''}
    {r r' s : ℕ} {co : W →+ ∀ a, Dual K (V a) →+ E} {co' : W' →+ ∀ a, Dual K (V' a) →+ E} {co'' : W'' →+ ∀ a, Dual K (V'' a) →+ E}
    (h : ACo θ μ r co) (h' : ACo θ μ' r' co') (h'' : ACo θ μ'' s co'') (hs : r + r' = s) (o : K →+* E)
    (ho : ∀ k, θ (algebraMap K B k) = o k) (cu : W →ₗ[B] W' →ₗ[B] W'')
    (cV : ∀ {a a' c : ℕ}, a + a' = c → V a → V' a' → V'' c)
    (hV : ∀ {a a' c : ℕ} (e : a + a' = c), ∃ b : V a →ₗ[K] V' a' →ₗ[K] V'' c, ∀ x y, b x y = cV e x y)
    (hμ : ∀ {a a' c : ℕ} (e : a + a' = c), a ≤ r → a' ≤ r' → ∀ y y', cu (μ a y) (μ' a' y') = μ'' c (cV e y y'))
    {m m' : ℕ → ℕ} (b : ∀ a, Basis (Fin (m a)) K (V a)) (b' : ∀ a, Basis (Fin (m' a)) K (V' a)) (c : ℕ) (φ : Dual K (V'' c))
    (w : W) (w' : W') :
    co'' (cu w w') c φ = ∑ p : (Finset.HasAntidiagonal.antidiagonal c : Finset (ℕ × ℕ)), ∑ t, ∑ t',
      co w p.1.1 ((b p.1.1).coord t) * co' w' p.1.2 ((b' p.1.2).coord t') *
        o (φ (cV (Finset.HasAntidiagonal.mem_antidiagonal.1 p.2) (b p.1.1 t) (b' p.1.2 t'))) := by sorry
