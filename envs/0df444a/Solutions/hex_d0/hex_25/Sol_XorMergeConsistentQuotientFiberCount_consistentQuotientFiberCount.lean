-- Prove2me | solution 1 for XorMergeConsistentQuotientFiberCount.consistentQuotientFiberCount
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-11-30T18:20:37.29262+00:00
-- url     : https://prove2.me/submissions/731a93e6-c4a5-4cf6-98ee-00167908aafc

import Definitions.hex_13.hex_be.Def_T69LegacyXorMerge
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
namespace XorMergeConsistentQuotientFiberCount

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

variable {m n l d o : ℕ}
variable (bag : BagSpace n →ₗ[ZMod 2] (Fin m → ZMod 2))
variable (left : (Fin l → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
variable (right : (Fin d → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
variable (outside : (Fin o → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2))
variable (rhs : Fin m → ZMod 2)

/-- Project a full solution to its bag, left, and right coordinates. -/
private noncomputable def projectFiber :
    {w : FullDomain n l d o // FullMap bag left right outside w = rhs} →
      {z // z ∈ SatisfyingTriples bag left right outside rhs} := by
  intro w
  refine ⟨(w.1.1, w.1.2.1, w.1.2.2.1), ?_⟩
  simp only [SatisfyingTriples, Finset.mem_filter, Finset.mem_univ, true_and,
    LinearMap.mem_range]
  refine ⟨w.1.2.2.2, ?_⟩
  have hw := w.2
  change bag w.1.1 + left w.1.2.1 + right w.1.2.2.1 + outside w.1.2.2.2 = rhs at hw
  apply eq_sub_iff_add_eq.mpr
  simpa [add_comm] using hw

/-- Injectivity of the outside columns makes projection a bijection. -/
private theorem projectFiber_bijective (hout : Function.Injective outside) :
    Function.Bijective (projectFiber bag left right outside rhs) := by
  constructor
  · intro x y hxy
    have hp := congrArg Subtype.val hxy
    dsimp [projectFiber] at hp
    rcases x with ⟨⟨xb, xl, xr, xo⟩, hx⟩
    rcases y with ⟨⟨yb, yl, yr, yo⟩, hy⟩
    change (xb, xl, xr) = (yb, yl, yr) at hp
    obtain ⟨hb, htail⟩ := Prod.mk.inj hp
    obtain ⟨hl, hr⟩ := Prod.mk.inj htail
    subst yb
    subst yl
    subst yr
    change bag xb + left xl + right xr + outside xo = rhs at hx
    change bag xb + left xl + right xr + outside yo = rhs at hy
    have ho : xo = yo := hout (add_left_cancel (hx.trans hy.symm))
    subst yo
    rfl
  · intro z
    rcases z with ⟨⟨b, a, c⟩, hz⟩
    simp only [SatisfyingTriples, Finset.mem_filter, Finset.mem_univ, true_and,
      LinearMap.mem_range] at hz
    obtain ⟨w, hw⟩ := hz
    refine ⟨⟨(b, a, c, w), ?_⟩, ?_⟩
    · change bag b + left a + right c + outside w = rhs
      rw [hw]
      abel
    · apply Subtype.ext
      rfl


theorem consistentQuotientFiberCount : ConsistentQuotientFiberCount := by
  classical
  intro m n l d o r bag left right outside rhs _hleft _hright hout hconsistent hrank
  let f := FullMap bag left right outside
  obtain ⟨x0, hx0⟩ := hconsistent
  have hprojection :
      Fintype.card {w : FullDomain n l d o // f w = rhs} =
        Fintype.card {z // z ∈ SatisfyingTriples bag left right outside rhs} :=
    Fintype.card_congr
      (Equiv.ofBijective (projectFiber bag left right outside rhs)
        (projectFiber_bijective bag left right outside rhs hout))
  have htranslation :
      Fintype.card {w : FullDomain n l d o // f w = rhs} = Fintype.card f.ker := by
    have hcard := Nat.card_congr (f.toAddMonoidHom.fiberEquivKer x0)
    change Nat.card {w : FullDomain n l d o // f w = f x0} =
      Nat.card f.ker at hcard
    have hx0' : f x0 = rhs := hx0
    rw [hx0'] at hcard
    simpa only [Nat.card_eq_fintype_card] using hcard
  have hdimension :
      Module.finrank (ZMod 2) (FullDomain n l d o) = n + l + d + o := by
    simp [FullDomain, BagSpace, Module.finrank_prod, Nat.add_assoc]
  have hnull := f.finrank_range_add_finrank_ker
  have hrank' : Module.finrank (ZMod 2) f.range = r := hrank
  have hnull' : r + Module.finrank (ZMod 2) f.ker = n + l + d + o := by
    simpa only [hrank', hdimension] using hnull
  have hexponent : Module.finrank (ZMod 2) f.ker = n + l + d + o - r := by
    omega
  have hker : Fintype.card f.ker = 2 ^ (n + l + d + o - r) := by
    have hcard := Module.card_eq_pow_finrank (K := ZMod 2) (V := f.ker)
    simpa only [ZMod.card, hexponent] using hcard
  calc
    (SatisfyingTriples bag left right outside rhs).card =
        Fintype.card {z // z ∈ SatisfyingTriples bag left right outside rhs} := by
      symm
      exact Fintype.card_coe _
    _ = Fintype.card {w : FullDomain n l d o // f w = rhs} := hprojection.symm
    _ = Fintype.card f.ker := htranslation
    _ = 2 ^ (n + l + d + o - r) := hker

end XorMergeConsistentQuotientFiberCount

theorem solution : XorMergeConsistentQuotientFiberCount.ConsistentQuotientFiberCount :=
  XorMergeConsistentQuotientFiberCount.consistentQuotientFiberCount

#print axioms solution
