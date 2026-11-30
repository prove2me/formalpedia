-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.H2.ACo.hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:37:46.494071+00:00
-- url     : https://prove2.me/submissions/8f825a59-5ef0-4e02-a096-2481e42434f6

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
namespace CrystallineSemistableComparison.HT.H2
namespace ACo
theorem _root_.solution {W' : Type 1} [AddCommGroup W'] [Module B' W'] {θ : B →+* E} {θ' : B' →+* E}
    {μ : ∀ a, V a →ₛₗ[algebraMap K B] W} {μ' : ∀ a, V' a →ₛₗ[algebraMap K B'] W'} {r r' : ℕ}
    {co : W →+ ∀ a, Dual K (V a) →+ E} {co' : W' →+ ∀ a, Dual K (V' a) →+ E} (h : ACo θ μ r co) (h' : ACo θ' μ' r' co')
    (hr : r ≤ r') {sB : B →+* B'} (sC : E →+* E) (hθ : ∀ b, θ' (sB b) = sC (θ b))
    (ho : ∀ k : K, sB (algebraMap K B k) = algebraMap K B' k) (f : W →ₛₗ[sB] W') (p : ∀ a, V a →ₗ[K] V' a) (u : ℕ → B')
    (hμ : ∀ a ≤ r, ∀ y, f (μ a y) = u a • μ' a (p a y)) (w : W) (a : ℕ) (φ : Dual K (V' a)) :
    co' (f w) a φ = θ' (u a) * sC (co w a (φ ∘ₗ p a)) := by
  have hw : w ∈ Submodule.span B {w : W | ∃ a ≤ r, ∃ y, w = μ a y} := h.span ▸ trivial
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨a', ha', y, rfl⟩ := hw
    rw [hμ a' ha', h'.smul]
    by_cases e : a = a'
    · subst e
      rw [h'.same a (ha'.trans hr), h.same a ha', ← hθ, ho]; rfl
    · rw [h'.diff a a' e, h.diff a a' e]; simp
  | zero => simp
  | add x y _ _ hx hy => simp only [map_add, Pi.add_apply, AddMonoidHom.add_apply, hx, hy, mul_add]
  | smul b x _ hx => rw [map_smulₛₗ, h'.smul, h.smul, hx, hθ, map_mul]; ring
end ACo
end CrystallineSemistableComparison.HT.H2
