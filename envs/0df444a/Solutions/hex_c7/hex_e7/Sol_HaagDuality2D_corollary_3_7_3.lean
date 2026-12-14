-- Prove2me | solution 1 for HaagDuality2D.corollary_3_7_3
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T13:02:42.014312+00:00
-- url     : https://prove2.me/submissions/9c752045-5f70-46a4-8443-44c0915a1240

import Mathlib
import Definitions.hex_e6.hex_e8.Def_HaagDuality2D_WeakHopf
import Definitions.hex_f8.hex_dd.Def_HaagDuality2D_Lattice
import Definitions.hex_f2.hex_f2.Def_HaagDuality2D_QuasiLocal
import Definitions.hex_3e.hex_07.Def_HaagDuality2D_TensorNetwork

open scoped TensorProduct ComplexOrder Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open Filter

open HaagDuality2D

/-- The zero C*-algebra `ℂ^0`. -/
abbrev ZeroAlg_c7e71e6c : Type := Fin 0 → ℂ

/-- Every linear map out of the zero algebra vanishes. -/
theorem zeroAlg_apply_c7e71e6c {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (f : ZeroAlg_c7e71e6c →ₗ[ℂ] M) (x : ZeroAlg_c7e71e6c) : f x = 0 := by
  rw [Subsingleton.elim x 0, map_zero]

/-- The (trivial) C*-weak Hopf structure on the zero algebra: all structure maps are `0`. -/
noncomputable def zeroCWHA_c7e71e6c : CWHA ZeroAlg_c7e71e6c where
  comul := 0
  counit := 0
  antipode := 0
  coassoc := Subsingleton.elim _ _
  counit_left := Subsingleton.elim _ _
  counit_right := Subsingleton.elim _ _
  comul_mul := fun _ _ => Subsingleton.elim _ _
  comul_star := fun _ => Subsingleton.elim _ _
  unit_weak_left := Subsingleton.elim _ _
  unit_weak_right := Subsingleton.elim _ _
  counit_weak_left := fun x y z => by simp
  counit_weak_right := fun x y z => by simp
  antipode_left := fun _ => Subsingleton.elim _ _
  antipode_right := fun _ => Subsingleton.elim _ _
  antipode_antimul := fun _ _ => Subsingleton.elim _ _
  antipode_anticomul := fun _ => Subsingleton.elim _ _

/-- The zero algebra paired with itself by the zero pairing (its own dual). -/
noncomputable def zeroPair_c7e71e6c : CWHAPair ZeroAlg_c7e71e6c ZeroAlg_c7e71e6c where
  hA := zeroCWHA_c7e71e6c
  hB := zeroCWHA_c7e71e6c
  pair := 0
  pair_bijective := ⟨fun x y _ => Subsingleton.elim x y, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  pair_flip_bijective := ⟨fun x y _ => Subsingleton.elim x y, fun _ => ⟨0, Subsingleton.elim _ _⟩⟩
  pair_mul := fun ϕ ψ x => by simp [zeroAlg_apply_c7e71e6c]
  pair_one := fun x => by simp [zeroAlg_apply_c7e71e6c]
  pair_star := fun ϕ x => by simp [zeroAlg_apply_c7e71e6c]
  pair_comul := fun ϕ x y => by simp [zeroAlg_apply_c7e71e6c]
  pair_counit := fun ϕ => by simp [zeroAlg_apply_c7e71e6c]
  pair_antipode := fun ϕ x => by simp [zeroAlg_apply_c7e71e6c]
  pair_star' := fun ϕ x => by simp [zeroAlg_apply_c7e71e6c]

/-- The unique unital `*`-homomorphism from the zero algebra to `M_0(ℂ)`. -/
noncomputable def zeroRep_c7e71e6c : ZeroAlg_c7e71e6c →⋆ₐ[ℂ] Matrix (Fin 0) (Fin 0) ℂ where
  toFun := fun _ => 0
  map_one' := Subsingleton.elim _ _
  map_mul' := fun _ _ => Subsingleton.elim _ _
  map_zero' := rfl
  map_add' := fun _ _ => Subsingleton.elim _ _
  commutes' := fun _ => Subsingleton.elim _ _
  map_star' := fun _ => Subsingleton.elim _ _

theorem solution : ¬ (∀ {A B : Type} [inst : CStarAlgebra A] [inst_1 : PartialOrder A]
    [inst_2 : StarOrderedRing A] [inst_3 : FiniteDimensional ℂ A]
    [inst_4 : CStarAlgebra B] [inst_5 : PartialOrder B] [inst_6 : StarOrderedRing B]
    (P : CWHAPair A B) {n : ℕ}
    (Φ : A →⋆ₐ[ℂ] Matrix (Fin n) (Fin n) ℂ) (hΦ : Function.Injective Φ) (hbic : P.IsBiconnected),
    ∃ ω₀ : QLState (Dir → Fin n),
      ω₀.IsFrustrationFree (P.Theta Φ) ∧ ω₀.IsPure ∧
      (∀ ω : QLState (Dir → Fin n), ω.IsFrustrationFree (P.Theta Φ) → ω.val = ω₀.val) ∧
      ∀ (Λs : ℕ → Finset Site) (Xs : (k : ℕ) → EuclideanSpace ℂ (bdry (Λs k) → Fin n)),
        (∀ k, IsRectangle (Λs k)) → Monotone Λs → (∀ S : Finset Site, ∃ k, S ⊆ Λs k) →
        (∀ k, P.omegaLX Φ (Λs k) (Xs k) 1 = 1) →
        ∀ (S : Finset Site) (O : LocalAlg (Dir → Fin n) S),
          Tendsto (fun k => P.omegaLX Φ (Λs k) (Xs k) (ext (Λs k) O)) atTop (𝓝 (ω₀.val S O))) := by
  intro H
  -- every submodule of the zero module is `⊥`, so the zero pair is biconnected
  have hbic : zeroPair_c7e71e6c.IsBiconnected :=
    ⟨fun W₁ _ _ _ _ _ _ _ => Or.inl ((Submodule.eq_bot_iff W₁).mpr fun x _ => Subsingleton.elim x 0),
     fun W₁ _ _ _ _ _ _ _ => Or.inl ((Submodule.eq_bot_iff W₁).mpr fun x _ => Subsingleton.elim x 0)⟩
  obtain ⟨ω₀, -⟩ := H (A := ZeroAlg_c7e71e6c) (B := ZeroAlg_c7e71e6c) (P := zeroPair_c7e71e6c)
    (n := 0) (Φ := zeroRep_c7e71e6c) (fun x y _ => Subsingleton.elim x y) hbic
  -- but there is no state for the empty site space `Dir → Fin 0`
  obtain ⟨S, hS⟩ : ∃ S : Finset Site, IsEmpty (S → Dir → Fin 0) :=
    ⟨{((0 : ℤ), (0 : ℤ))},
      ⟨fun f => Fin.elim0 (f ⟨((0 : ℤ), (0 : ℤ)), Finset.mem_singleton_self _⟩ 0)⟩⟩
  have key : ∀ M : LocalAlg (Dir → Fin 0) S, ω₀.val S M = 0 := fun M => by
    have hM : M = 0 := by
      ext i j
      exact hS.elim i
    rw [hM, map_zero]
  have h := ω₀.unital S
  rw [key] at h
  exact zero_ne_one h
