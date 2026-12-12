-- Prove2me | solution 1 for CoupledLayerCodes.lemma_2
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-12T06:53:00.467174+00:00
-- url     : https://prove2.me/submissions/d8d2b678-e854-422c-acb2-901c06d2364f

import Mathlib
import Definitions.hex_1f.hex_ae.Def_CoupledLayerCodes_Pauli
import Definitions.hex_96.hex_b3.Def_CoupledLayerCodes_CSS

open CoupledLayerCodes

set_option autoImplicit false

/-! Steps for Lemma 2, stated as generic facts about `dot` and `lin` on finitely supported
`𝔽₂`-vectors, so that `solution` is just glue. -/

namespace P2MHole01_7cb3fb77
universe u_4 u_3 u_2 u_1
-- Helper 1: swap the order of two finite sums (raw Finset form).
def sum_swap {α β R} [CommRing R] (s : Finset α) (t : Finset β) (f : α → β → R) :
    (∑ a ∈ s, ∑ b ∈ t, f a b) = ∑ b ∈ t, ∑ a ∈ s, f a b := by
  rw [Finset.sum_comm]

-- Helper 2: dot ((lin F) μ) v = μ.sum (fun i a => a • dot (F i) v)
def dot_lin_eq {I Q : Type*} (F : I → Q →₀ ZMod 2) (μ : I →₀ ZMod 2) (v : Q →₀ ZMod 2) :
    dot ((lin F) μ) v = μ.sum (fun i a => a • dot (F i) v) := by
  simp [dot, dotL, lin, Finsupp.linearCombination_apply, Finsupp.sum, smul_eq_mul]
  -- goal becomes: ∑ x ∈ v.support, v x * ∑ x_1 ∈ μ.support, μ x_1 * (F x_1) x
  --            = ∑ x ∈ μ.support, μ x * ∑ x_1 ∈ v.support, v x_1 * (F x) x_1
  calc
    _ = ∑ x ∈ v.support, ∑ x_1 ∈ μ.support, v x * (μ x_1 * (F x_1) x) := by
      rw [Finset.sum_congr rfl fun x hx => by rw [Finset.mul_sum]]
    _ = ∑ x_1 ∈ μ.support, ∑ x ∈ v.support, v x * (μ x_1 * (F x_1) x) := sum_swap v.support μ.support fun x x_1 => v x * (μ x_1 * (F x_1) x)
    _ = ∑ x_1 ∈ μ.support, μ x_1 * ∑ x ∈ v.support, v x * (F x_1) x := by
      rw [Finset.sum_congr rfl fun x_1 hx_1 =>
        by show ∑ x ∈ v.support, v x * (μ x_1 * (F x_1) x) =
                 μ x_1 * ∑ x ∈ v.support, v x * (F x_1) x
           rw [Finset.sum_congr rfl (fun x hx => by
                show v x * (μ x_1 * (F x_1) x) = μ x_1 * (v x * (F x_1) x)
                ring)]
           rw [← Finset.mul_sum]]
    _ = ∑ x ∈ μ.support, μ x * ∑ x_1 ∈ v.support, v x_1 * (F x) x_1 := by
      rfl

theorem solution {I : Type u_1} {J : Type u_2} {Q : Type u_3} {Qx : Type u_4}
  (F : I → Q →₀ ZMod (2 : ℕ)) (F' : I → Qx →₀ ZMod (2 : ℕ)) (H : J → Q →₀ ZMod (2 : ℕ)) (G : J → Qx →₀ ZMod (2 : ℕ))
  (h : ∀ (i : I) (j : J), dot (F i) (H j) = dot (F' i) (G j)) (μ : I →₀ ZMod (2 : ℕ)) (j : J) :
  dot ((lin F) μ) (H j) = dot ((lin F') μ) (G j) := by
  calc
    dot ((lin F) μ) (H j) = μ.sum (fun i a => a • dot (F i) (H j)) := dot_lin_eq F μ (H j)
    _ = μ.sum (fun i a => a • dot (F' i) (G j)) := by
      apply Finsupp.sum_congr
      intro i a
      rw [h i j]
    _ = dot ((lin F') μ) (G j) := (dot_lin_eq F' μ (G j)).symm
end P2MHole01_7cb3fb77

/-- Linearity of a commuting diagram: if `dot (F i) (H j) = dot (F' i) (G j)` pointwise, then the
same holds after taking the linear combination in the `i`-index. -/
theorem cone_push {I J Q Qx : Type*}
    (F : I → Q →₀ ZMod 2) (F' : I → Qx →₀ ZMod 2) (H : J → Q →₀ ZMod 2) (G : J → Qx →₀ ZMod 2)
    (h : ∀ i j, dot (F i) (H j) = dot (F' i) (G j)) (μ : I →₀ ZMod 2) (j : J) :
    dot (lin F μ) (H j) = dot (lin F' μ) (G j) := by
  (first | exact P2MHole01_7cb3fb77.solution F F' H G h μ j | (apply P2MHole01_7cb3fb77.solution <;> assumption))

namespace P2MHole02_2acf5639
universe u_1
theorem solution {Q : Type u_1} (w : Q →₀ ZMod (2 : ℕ)) :
  dot (0 : Q →₀ ZMod (2 : ℕ)) w = (0 : ZMod (2 : ℕ)) := by
  simp [dot, dotL, Finsupp.linearCombination, Finsupp.sum]
end P2MHole02_2acf5639

/-- The overlap with the zero vector is `0`. -/
theorem dot_zero_l {Q : Type*} (w : Q →₀ ZMod 2) : dot 0 w = 0 := by
  (first | exact P2MHole02_2acf5639.solution w | (apply P2MHole02_2acf5639.solution <;> assumption))

namespace P2MHole03_bd7c07a0
universe u_2 u_1
/-- The overlap is linear in the `lin`-argument: `dot x ((lin G) f) = ∑_i f_i dot x (G i)`. -/
lemma dot_lin_sum {I Qx : Type*} (G : I → Qx →₀ ZMod 2) (x : Qx →₀ ZMod 2) (f : I →₀ ZMod 2) :
    dot x ((lin G) f) = f.sum fun i c => c • dot x (G i) := by
  rw [dot, lin, Finsupp.apply_linearCombination (ZMod 2) (dotL x) G f, Finsupp.linearCombination_apply]
  rfl

/-- `dot x (single q 1) = x q`. -/
lemma dot_single_q {Qx : Type*} (x : Qx →₀ ZMod 2) (q : Qx) :
    dot x (Finsupp.single q 1) = x q := by
  rw [dot, dotL, Finsupp.linearCombination_apply]
  simp

theorem solution {I : Type u_1} {Qx : Type u_2} (G : I → Qx →₀ ZMod (2 : ℕ))
  (hG : Function.Surjective ⇑(lin G)) (x : Qx →₀ ZMod (2 : ℕ)) (h : ∀ (i : I), dot x (G i) = (0 : ZMod (2 : ℕ))) :
  x = (0 : Qx →₀ ZMod (2 : ℕ)) := by
  apply Finsupp.ext
  intro q
  have hq : x q = 0 := by
    obtain ⟨f, hf⟩ := hG (Finsupp.single q 1)
    have h1 : dot x ((lin G) f) = dot x (Finsupp.single q 1) := by
      rw [hf]
    have h2 : dot x ((lin G) f) = 0 := by
      rw [dot_lin_sum G x f]
      simp [h]
    have h3 : dot x (Finsupp.single q 1) = x q := dot_single_q x q
    rw [← h3, ← h1, h2]
  exact hq
end P2MHole03_bd7c07a0

/-- If `x` is orthogonal to a family `{G i}` whose `lin` is surjective, then `x = 0`.
(Since `lin G` is onto, every vector is a linear combination of the `G i`, and `dot x ·` is linear.) -/
theorem dot_surj_zero {I Qx : Type*} (G : I → Qx →₀ ZMod 2) (hG : Function.Surjective (lin G))
    (x : Qx →₀ ZMod 2) (h : ∀ i, dot x (G i) = 0) : x = 0 := by
  (first | exact P2MHole03_bd7c07a0.solution G hG x h | (apply P2MHole03_bd7c07a0.solution <;> assumption))

/-- **Lemma 2** (arXiv:2608.10069v1, Appendix A, p. 30).
If assumption 1 is satisfied (`δ'₁` and `d'₁` surjective), then `Ker ε_x ⊆ Ker ε'_x` and
`Ker ε_z ⊆ Ker ε'_z`. -/
theorem solution {A1 Q1 B1 Ex Qx Ez Qz : Type*} (C : CSSCode A1 Q1 B1) (KX : XCone Q1 B1 Ex Qx)
    (KZ : ZCone A1 Q1 Ez Qz) (hX : KX.IsValid C) (hZ : KZ.IsValid C)
    (h1 : Function.Surjective (lin KZ.δ') ∧ Function.Surjective (lin KX.d')) :
    LinearMap.ker (lin KX.ε) ≤ LinearMap.ker (lin KX.ε') ∧
      LinearMap.ker (lin KZ.ε) ≤ LinearMap.ker (lin KZ.ε') := by
  constructor
  · intro μ hμ
    rw [LinearMap.mem_ker] at hμ
    have hd : ∀ b, dot (lin KX.ε' μ) (KX.d' b) = 0 := by
      intro b
      rw [← (cone_push KX.ε KX.ε' C.d KX.d' hX μ b), hμ]
      exact dot_zero_l (C.d b)
    rw [LinearMap.mem_ker]
    exact dot_surj_zero KX.d' h1.2 (lin KX.ε' μ) hd
  · intro μ hμ
    rw [LinearMap.mem_ker] at hμ
    have hd : ∀ a, dot (lin KZ.ε' μ) (KZ.δ' a) = 0 := by
      intro a
      rw [← (cone_push KZ.ε KZ.ε' C.δ KZ.δ' hZ μ a), hμ]
      exact dot_zero_l (C.δ a)
    rw [LinearMap.mem_ker]
    exact dot_surj_zero KZ.δ' h1.1 (lin KZ.ε' μ) hd
