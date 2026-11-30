-- Prove2me | solution 1 for Erdos274.minimal_normal_is_elementary_abelian
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:24:09.039151+00:00
-- url     : https://prove2.me/submissions/9603f01b-2c92-4c19-8637-e1a7b4208d5a

module
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.GroupTheory.GroupAction.ConjAct
public import Mathlib.GroupTheory.PGroup
public import Mathlib.GroupTheory.Solvable
public import Mathlib.Order.Preorder.Finite
public import Definitions.hex_0a.hex_b9.Def_Erdos274_FiniteGroup_MinimalNormal
public import Theorems.hex_42.hex_08.Thm_Erdos274_commutator_self_eq_bot_of_minimal_normal

set_option autoImplicit true
@[expose] public section
public section
open scoped IsMulCommutative
open Erdos274
namespace Erdos274
theorem _root_.solution
    {G : Type*} [Group G] [Group.IsSolvable G]
    {M : Subgroup G} [Finite M] (hMn : M.Normal) (hMne : M ≠ ⊥)
    (hmin : ∀ N : Subgroup G, N.Normal → N ≠ ⊥ → N ≤ M → N = M) :
    ∃ p a : ℕ, p.Prime ∧ 0 < a ∧ Nat.card M = p ^ a ∧
      IsMulCommutative M ∧ ∀ x : M, x ^ p = 1 := by
  have hMM : ⁅M, M⁆ = ⊥ :=
    commutator_self_eq_bot_of_minimal_normal hMn hMne hmin
  have hcomm : IsMulCommutative M :=
    Subgroup.le_centralizer_iff_isMulCommutative.mp
      (Subgroup.commutator_eq_bot_iff_le_centralizer.mp hMM)
  let : IsMulCommutative M := hcomm
  have hMcard_ne_one : Nat.card M ≠ 1 :=
    (M.one_lt_card_iff_ne_bot.mpr hMne).ne'
  obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hMcard_ne_one
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hxorder⟩ := exists_prime_orderOf_dvd_card' p hpdvd
  have hxne : x ≠ 1 := by
    intro hx
    exact hp.ne_one (hxorder.symm.trans (orderOf_eq_one_iff.mpr hx))
  let K : Subgroup M := (powMonoidHom p).ker
  have hxK : x ∈ K := by
    change x ^ p = 1
    rw [← hxorder]
    exact pow_orderOf_eq_one x
  have hKchar : K.Characteristic := by
    apply Subgroup.characteristic_iff_comap_le.mpr
    intro e y hy
    change (e y) ^ p = 1 at hy
    change y ^ p = 1
    apply e.injective
    simpa only [map_pow, map_one] using hy
  let : K.Characteristic := hKchar
  let N : Subgroup G := K.map M.subtype
  have hNnormal : N.Normal := by
    dsimp only [N]
    let : M.Normal := hMn
    infer_instance
  have hNne : N ≠ ⊥ := by
    intro hNbot
    have hxN : (x : G) ∈ N := ⟨x, hxK, rfl⟩
    have hxone : (x : G) = 1 := Subgroup.mem_bot.mp (hNbot ▸ hxN)
    exact hxne (Subtype.ext hxone)
  have hNle : N ≤ M := by
    rintro _ ⟨y, _, rfl⟩
    exact y.2
  have hNM : N = M := hmin N hNnormal hNne hNle
  have hexponent : ∀ y : M, y ^ p = 1 := by
    intro y
    have hyN : (y : G) ∈ N := by
      rw [hNM]
      exact y.2
    obtain ⟨z, hzK, hzy⟩ := hyN
    have hzy' : z = y := Subtype.ext hzy
    subst z
    exact hzK
  have hMp : IsPGroup p M := fun y ↦ ⟨1, by simpa using hexponent y⟩
  obtain ⟨a, hcard⟩ := IsPGroup.iff_card.mp hMp
  have ha : 0 < a := by
    by_contra ha
    have : a = 0 := Nat.eq_zero_of_not_pos ha
    subst a
    exact hMcard_ne_one (by simpa using hcard)
  exact ⟨p, a, hp, ha, hcard, hcomm, hexponent⟩
end Erdos274
