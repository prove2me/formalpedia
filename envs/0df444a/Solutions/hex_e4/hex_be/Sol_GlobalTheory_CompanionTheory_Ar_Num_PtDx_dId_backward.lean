-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.PtDx.dId_backward
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:06:54.974138+00:00
-- url     : https://prove2.me/submissions/8547c2b3-51d2-4822-b431-ea5fdfec6507

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_fb.hex_b5.Def_Development_AutomorphicSpectrum_Statements_AlgebraStatements_PolarisedFlagStatement
import Definitions.hex_1f.hex_6d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_MemFlagSubIff
import Definitions.hex_a9.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MemFirstLatticeIff
import Theorems.hex_d0.hex_07.Thm_GlobalTheory_CompanionTheory_Ar_Num_PtDx_mem_dId

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.PtDx
open GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.GR ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up
variable {o C : Type} [CommRing o] [Field C] [Algebra o C] (RC : Subalgebra o C)
  {F : Type} [Field F] {n : ℕ}
variable {Sg : Type} {r s : Sg → ℕ}
variable [DecidableEq F]
namespace GlobalTheory.CompanionTheory.Ar.Num.PtDx
theorem _root_.solution (D : LieLatticeData C F n Sg r s) (M : Submodule RC ((Fin n → F) → C))
    (hM : M.toAddSubgroup = D.M) (p : ℕ) (ψ : MulChar F RC) (χ : F → C)
    (hχ : ∀ a, χ a = ((ψ a : RC) : C)) (i : Fin n) (c' : RC)
    (hc : c' ∈ idealD p M (flagSub (Pi.basisFun F (Fin n)) (i : ℕ)) (Pi.basisFun F (Fin n) i) ψ) :
    (c' : C) ∈ D.dId RC p χ i := by
  obtain ⟨g, ⟨hgM, hadd⟩, h1, h2, h3⟩ := hc
  have hadd' : ∀ x y, g (x + y) - g x - g y ∈ pInt (C := C) RC p := hadd
  have hg0 : g 0 ∈ pInt (C := C) RC p := by
    have := Submodule.neg_mem _ (hadd' 0 0)
    simpa using this
  have hsum : ∀ (t : Finset (Fin n)) (y : Fin n → Fin n → F),
      (∑ j ∈ t, g (y j)) - g (∑ j ∈ t, y j) ∈ pInt (C := C) RC p := by
    intro t y
    induction t using Finset.induction_on with
    | empty =>
      have := Submodule.neg_mem _ hg0
      simpa using this
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have := Submodule.sub_mem _ ih (hadd' (y a) (∑ j ∈ t, y j))
      convert this using 1
      ring
  let l : Fin n → C := fun j => if j < i then 0 else if j = i then (c' : C) else
    g (Pi.basisFun F (Fin n) j)
  have hle : ∀ j, l j - g (Pi.basisFun F (Fin n) j) ∈ pInt (C := C) RC p := by
    intro j
    by_cases hj : j < i
    · have hK : Pi.basisFun F (Fin n) j ∈ flagSub (Pi.basisFun F (Fin n)) (i : ℕ) :=
        Submodule.subset_span ⟨j, hj, rfl⟩
      have := Submodule.neg_mem _ (h2 _ hK)
      simpa [l, hj] using this
    · by_cases hji : j = i
      · subst hji
        have := Submodule.neg_mem _ h3
        simpa [l] using this
      · simp [l, hj, hji]
  have hterm : ∀ (x : Fin n → F) j,
      l j * χ (x j) - g (x j • Pi.basisFun F (Fin n) j) ∈ pInt (C := C) RC p := by
    intro x j
    have h := Submodule.sub_mem _ (Submodule.smul_mem _ (ψ (x j)) (hle j)) (h1 (x j) (Pi.basisFun F (Fin n) j))
    convert h using 1
    simp only [Algebra.smul_def, hχ]
    have : algebraMap RC C (ψ (x j)) = (ψ (x j) : C) := rfl
    rw [this]
    ring
  refine (mem_dId RC D p χ i _).2 ⟨l, ⟨g, (hM ▸ hgM : g ∈ D.M), fun x => ?_⟩, fun j hj => ?_, ?_⟩
  · have hx : ∑ j, x j • Pi.basisFun F (Fin n) j = x := by
      simpa using (Pi.basisFun F (Fin n)).sum_repr x
    have h := Submodule.add_mem _ (Submodule.sum_mem _ fun j (_ : j ∈ Finset.univ) => hterm x j)
      (hsum Finset.univ fun j => x j • Pi.basisFun F (Fin n) j)
    convert h using 1
    rw [hx, Finset.sum_sub_distrib]
    ring
  · have hj' : j < i := hj
    simp [l, hj']
  · simp [l]
end GlobalTheory.CompanionTheory.Ar.Num.PtDx
