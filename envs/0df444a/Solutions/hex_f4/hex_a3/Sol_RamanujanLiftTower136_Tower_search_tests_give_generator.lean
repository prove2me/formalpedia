-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.search_tests_give_generator
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:58:07.497261+00:00
-- url     : https://prove2.me/submissions/5c1d70d5-41dc-4b4c-8cf2-a4542ac8ac96

import Definitions.hex_b8.hex_bb.Def_RLT136_LibE

namespace RamanujanLiftTower136.Tower.GP136
open RamanujanLiftTower136.Tower

theorem ker_redP (p : ℕ) (hp : admissible p) : RingHom.ker (redP p hp) = P p :=
  le_antisymm (fun x hx => mem_P_of p hp x hx) (P_le_ker p hp)

theorem redP_surj (p : ℕ) (hp : admissible p) : Function.Surjective (redP p hp) := by
  intro x
  haveI : NeZero p := ⟨hp.1.ne_zero⟩
  refine ⟨(x.val : OF), ?_⟩
  rw [map_natCast]; exact ZMod.natCast_zmod_val x

noncomputable def residueEquivP (p : ℕ) (hp : admissible p) : OF ⧸ P p ≃+* ZMod p :=
  (Ideal.quotEquivOfEq (ker_redP p hp).symm).trans
    (RingHom.quotientKerEquivOfSurjective (redP_surj p hp))


theorem absNorm_span (z : OF) :
    ((Ideal.absNorm (Ideal.span {z}) : ℕ) : ℚ) = |QuadraticAlgebra.norm (z : F)| := by
  rw [Ideal.absNorm_span_singleton, Nat.cast_natAbs, Int.cast_abs, Algebra.coe_norm_int,
    Algebra.norm_apply, ← QuadraticAlgebra.det_toLinearMap_eq_norm]
  rfl

theorem absNorm_coords (z : OF) (a b : ℤ) (h : (z : F) = a + b * omega) :
    Ideal.absNorm (Ideal.span {z}) = (a ^ 2 + a * b - 4 * b ^ 2).natAbs := by
  have hz : (z : F) = ⟨a + b / 2, b / 2⟩ := by
    rw [h, omega_eq']; ext <;> simp <;> ring
  have hc := coords_eq z a b hz
  have h1 := absNorm_span z
  rw [norm_coords, hc.1, hc.2] at h1
  have h2 : (((a ^ 2 + a * b - 4 * b ^ 2).natAbs : ℕ) : ℚ) = |((a : ℚ) ^ 2 + a * b - 4 * b ^ 2)| := by
    rw [Nat.cast_natAbs, Int.cast_abs]; push_cast; ring_nf
  exact_mod_cast h1.trans h2.symm

theorem absNorm_Q : Ideal.absNorm Q = 2 := by
  rw [Q_eq_span]
  have h1 := absNorm_span etaQ
  have hc := coords_eq etaQ 2 (-1) (by rw [coe_etaQ]; ext <;> norm_num)
  rw [norm_coords, hc.1, hc.2] at h1
  have h2 : ((Ideal.absNorm (Ideal.span {etaQ}) : ℕ) : ℚ) = 2 := by rw [h1]; norm_num
  exact_mod_cast h2

theorem absNorm_P (p : ℕ) (hp : admissible p) : Ideal.absNorm (P p) = p := by
  rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_congr (residueEquivP p hp).toEquiv,
    Nat.card_zmod]


theorem eq_of_le_absNorm {I J : Ideal OF} (hle : I ≤ J) (hJ : J ≠ ⊥)
    (hn : Ideal.absNorm I = Ideal.absNorm J) : I = J := by
  obtain ⟨K, hK⟩ := Ideal.dvd_iff_le.mpr hle
  have hJ0 : Ideal.absNorm J ≠ 0 := by rwa [Ne, Ideal.absNorm_eq_zero_iff]
  have : Ideal.absNorm K = 1 := by
    have h := congrArg Ideal.absNorm hK
    rw [map_mul, ← hn] at h
    rw [← hn] at hJ0
    exact (Nat.mul_eq_left hJ0).mp h.symm
  rw [Ideal.absNorm_eq_one_iff] at this
  rw [hK, this, Ideal.mul_top]

theorem search_hit (p : ℕ) (hp : admissible p) (z : OF) (a b : ℤ) (h : (z : F) = a + b * omega)
    (hN : a ^ 2 + a * b - 4 * b ^ 2 = p) (hP : (a + b * (smallerRoot p : ℤ)) % (p : ℤ) = 0) :
    Ideal.span {z} = P p := by
  have hz : (z : F) = ⟨a + b / 2, b / 2⟩ := by
    rw [h, omega_eq']; ext <;> simp <;> ring
  have hc := coords_eq z a b hz
  have hmem : z ∈ P p := by
    apply mem_P_of p hp
    show toZMod p _ _ z = 0
    rw [toZMod_apply, hc.1, hc.2]
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr (Int.dvd_of_emod_eq_zero hP)
    push_cast at this; exact this
  apply eq_of_le_absNorm ((Ideal.span_singleton_le_iff_mem _).mpr hmem) (P_ne_bot p hp)
  rw [absNorm_coords z a b h, absNorm_P p hp, hN]; rfl

theorem gen_props (p : ℕ) (hp : admissible p) (z : OF) (hz : Ideal.span {z} = P p) :
    z ∈ P p ∧ |QuadraticAlgebra.norm (z : F)| = p := by
  refine ⟨hz ▸ Ideal.mem_span_singleton_self z, ?_⟩
  rw [← absNorm_span, hz, absNorm_P p hp]

theorem mem_norm (p : ℕ) (hp : admissible p) (z : OF) (hmem : z ∈ P p)
    (hN : |QuadraticAlgebra.norm (z : F)| = p) : Ideal.span {z} = P p := by
  apply eq_of_le_absNorm ((Ideal.span_singleton_le_iff_mem _).mpr hmem) (P_ne_bot p hp)
  have h1 := absNorm_span z
  rw [hN] at h1
  rw [absNorm_P p hp]; exact_mod_cast h1

end RamanujanLiftTower136.Tower.GP136

open RamanujanLiftTower136.Tower in
theorem solution :
    ∀ p : ℕ, admissible p →
      (∀ z : OF, z ∈ P p → |QuadraticAlgebra.norm (z : F)| = p → Ideal.span {z} = P p) ∧
      (∀ (z : OF) (a b : ℤ), (z : F) = a + b * omega → a ^ 2 + a * b - 4 * b ^ 2 = p →
        (a + b * (smallerRoot p : ℤ)) % (p : ℤ) = 0 → Ideal.span {z} = P p) ∧
      (∀ z : OF, Ideal.span {z} = P p → z ∈ P p ∧ |QuadraticAlgebra.norm (z : F)| = p) := fun p hp =>
  ⟨RamanujanLiftTower136.Tower.GP136.mem_norm p hp, RamanujanLiftTower136.Tower.GP136.search_hit p hp,
    RamanujanLiftTower136.Tower.GP136.gen_props p hp⟩
