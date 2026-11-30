-- Prove2me | solution 1 for WeilConjectures.exists_qladic_lower_half_vconj_of_dim_two
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:05:22.35857+00:00
-- url     : https://prove2.me/submissions/76362efe-e2cb-48e1-8443-6324d6e1c619
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction
import Theorems.hex_0c.hex_84.Thm_WeilConjectures_exists_qladic_lower_half_conj_dual_of_dim_two
import Theorems.hex_50.hex_4e.Thm_WeilConjectures_exists_vconj_of_conj_dual

open AlgebraicGeometry CategoryTheory Polynomial
open WeilConjectures

/-!
Alpoge wormhole for surfaces (`eccc9e70`):
geometric conj-dual package (Lefschetz pencil → curves, MSC 14J29/14F20)
+ LA inverse of `exists_dualEquiv_of_conj_eq_smul_symm` (MSC 15).
-/

theorem solution (p : ℕ) [Fact p.Prime]
    (k : Type) [Field k] [Finite k] [CharP k p]
    (X : Scheme.{0}) (f : X ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 2 f] [GeometricallyIrreducible f]
    (hproj : IsProjectiveOver k f)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓp : ℓ ≠ p) :
    ∃ (V : ℕ → Type) (_ : ∀ i, AddCommGroup (V i)) (_ : ∀ i, Module (Padic ℓ) (V i))
      (_ : ∀ i, Module.Finite (Padic ℓ) (V i))
      (F : ∀ i, V i ≃ₗ[Padic ℓ] V i)
      (gMid : V 2 ≃ₗ[Padic ℓ] V 2),
      (∀ m : ℕ, 0 < m →
        (pointCount p f m : Padic ℓ) =
          1 + ((Nat.card k : Padic ℓ) ^ 2) ^ m +
            (-1 : Padic ℓ) ^ 2 *
              LinearMap.trace (Padic ℓ) (V 2) ((F 2 : V 2 →ₗ[Padic ℓ] V 2) ^ m) +
            ∑ i ∈ Finset.Ico 1 2,
              (-1 : Padic ℓ) ^ i *
                (LinearMap.trace (Padic ℓ) (V i) ((F i : V i →ₗ[Padic ℓ] V i) ^ m) +
                 ((Nat.card k : Padic ℓ) ^ 2) ^ m *
                   LinearMap.trace (Padic ℓ) (V i) (((F i).symm : V i →ₗ[Padic ℓ] V i) ^ m))) ∧
      (gMid.conj (F 2 : V 2 →ₗ[Padic ℓ] V 2) =
        (((Nat.card k : Padic ℓ) ^ 2) • ((F 2).symm : V 2 →ₗ[Padic ℓ] V 2))) ∧
      (∀ i, 1 ≤ i → i ≤ 2 → ∃ W : ℤ[X], W.Monic ∧ aeval (F i : V i →ₗ[Padic ℓ] V i) W = 0 ∧
        ∀ z : ℂ, aeval z W = 0 → ‖z‖ = (Nat.card k : ℝ) ^ ((i : ℝ) / 2)) := by
  obtain ⟨V, hVAdd, hVMod, hVFin, F, eMid, htr, he, hW⟩ :=
    WeilConjectures.exists_qladic_lower_half_conj_dual_of_dim_two p k X f hproj ℓ hℓp
  let _ : ∀ i, AddCommGroup (V i) := hVAdd
  let _ : ∀ i, Module (Padic ℓ) (V i) := hVMod
  let _ : ∀ i, Module.Finite (Padic ℓ) (V i) := hVFin
  obtain ⟨gMid, hg⟩ :=
    WeilConjectures.exists_vconj_of_conj_dual (F 2) ((Nat.card k : Padic ℓ) ^ 2) eMid he
  exact ⟨V, hVAdd, hVMod, hVFin, F, gMid, htr, hg, hW⟩
