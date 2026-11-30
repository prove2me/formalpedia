-- Prove2me | solution 1 for Erdos274.ExactEight.transitive_or_dvd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:30:08.255177+00:00
-- url     : https://prove2.me/submissions/e3765fd9-b16f-4949-a700-639493d7b2dc

module
public import Definitions.hex_0e.hex_29.Def_Erdos274_KnownCases_Solvable_Chamber
public import Definitions.hex_b0.hex_7d.Def_Erdos274_KnownCases_Solvable_CyclotomicBlock
public import Definitions.hex_9c.hex_28.Def_Erdos274_KnownCases_Solvable_ExactEight
public import Theorems.hex_0c.hex_75.Thm_Subgroup_PrimeNormalChain_map


set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.ExactEight
open MulAction QuotientShadow SevenJoin Chamber CyclotomicBlock
universe u v
variable {H : Type u} [Group H] [Finite H]
namespace Erdos274.ExactEight
theorem _root_.solution {p : ℕ} [hp : Fact p.Prime] {Y₀ Y P : Subgroup H}
    (hP : IsPGroup p P) (hPY : P ≤ Y) (hY₀ : Y₀.index = p + 1)
    (hnt : ∃ x ∈ P, ∃ b : H, b * x * b⁻¹ ∉ Y₀) :
    (∀ h : H, ∃ a ∈ Y₀, ∃ b ∈ Y, h = a * b) ∨ (p + 1) ∣ Y.index := by
  classical
  have hp2 := hp.out.two_le
  have hX : Nat.card (H ⧸ Y₀) = p + 1 := hY₀
  -- the fixed points of `P` on `H/Y₀`: exactly one
  have hlt : (fixedPoints P (H ⧸ Y₀)).ncard < p + 1 := by
    obtain ⟨x, hx, b, hb⟩ := hnt
    have hne : ((b⁻¹ : H) : H ⧸ Y₀) ∉ fixedPoints P (H ⧸ Y₀) := by
      intro hfix
      have h := hfix ⟨x, hx⟩
      change (((x * b⁻¹ : H) : H ⧸ Y₀) = ((b⁻¹ : H) : H ⧸ Y₀)) at h
      rw [QuotientGroup.eq] at h
      apply hb
      have e : b * x * b⁻¹ = ((x * b⁻¹)⁻¹ * b⁻¹)⁻¹ := by group
      rw [e]
      exact Y₀.inv_mem h
    rw [← hX, ← Set.ncard_univ]
    exact Set.ncard_lt_ncard (Set.ssubset_univ_iff.mpr fun h ↦ hne (h ▸ Set.mem_univ _))
  have hone : (fixedPoints P (H ⧸ Y₀)).ncard = 1 := by
    have hmod := hP.card_modEq_card_fixedPoints (H ⧸ Y₀)
    rw [hX, Nat.card_coe_set_eq] at hmod
    have hm : (p + 1) % p = (fixedPoints P (H ⧸ Y₀)).ncard % p := hmod
    rw [Nat.add_mod_left, Nat.mod_eq_of_lt (by omega : 1 < p)] at hm
    rcases Nat.lt_or_ge (fixedPoints P (H ⧸ Y₀)).ncard p with h | h
    · rw [Nat.mod_eq_of_lt h] at hm
      omega
    · rw [show (fixedPoints P (H ⧸ Y₀)).ncard = p by omega, Nat.mod_self] at hm
      omega
  obtain ⟨x₀, hx₀⟩ := Set.ncard_eq_one.mp hone
  -- the complement of the `Y`-orbit of `x₀`, as a `P`-set
  let S : SubMulAction P (H ⧸ Y₀) :=
    { carrier := (orbit Y x₀)ᶜ
      smul_mem' := by
        intro c z hz hmem
        apply hz
        obtain ⟨y, hy⟩ := mem_orbit_iff.mp hmem
        refine mem_orbit_iff.mpr ⟨⟨(c : H)⁻¹, Y.inv_mem (hPY c.2)⟩ * y, ?_⟩
        rw [mul_smul, hy]
        exact inv_smul_smul (c : H) z }
  have hS : Nat.card (fixedPoints P S) = 0 := by
    rw [Nat.card_eq_zero]
    refine Or.inl ⟨fun ⟨z, hz⟩ ↦ ?_⟩
    have hz' : (z : H ⧸ Y₀) ∈ fixedPoints P (H ⧸ Y₀) := fun c ↦ congrArg Subtype.val (hz c)
    rw [hx₀, Set.mem_singleton_iff] at hz'
    have hzS : (z : H ⧸ Y₀) ∉ orbit Y x₀ := z.2
    rw [hz'] at hzS
    exact hzS (mem_orbit_self x₀)
  have hdvd : p ∣ (orbit Y x₀)ᶜ.ncard := by
    have hmod := hP.card_modEq_card_fixedPoints S
    rw [hS] at hmod
    exact (Nat.modEq_zero_iff_dvd).mp hmod
  have hsum := Set.ncard_add_ncard_compl (orbit Y x₀)
  rw [hX] at hsum
  have hpos : 0 < (orbit Y x₀).ncard :=
    (Set.ncard_pos (Set.toFinite _)).mpr ⟨x₀, mem_orbit_self x₀⟩
  rcases Nat.eq_zero_or_pos (orbit Y x₀)ᶜ.ncard with h0 | h0
  · -- `Y` is transitive on `H/Y₀`
    left
    have horb : orbit Y x₀ = Set.univ := by
      rw [Set.ncard_eq_zero, Set.compl_empty_iff] at h0
      exact h0
    intro h
    obtain ⟨y₁, hy₁⟩ := mem_orbit_iff.mp (horb ▸ Set.mem_univ ((h⁻¹ : H) : H ⧸ Y₀))
    obtain ⟨y₂, hy₂⟩ := mem_orbit_iff.mp (horb ▸ Set.mem_univ ((1 : H) : H ⧸ Y₀))
    have h3 : (y₁ * y₂⁻¹) • ((1 : H) : H ⧸ Y₀) = ((h⁻¹ : H) : H ⧸ Y₀) := by
      rw [← hy₂, ← hy₁, mul_smul, inv_smul_smul]
    change (((((y₁ * y₂⁻¹ : Y) : H) * 1 : H) : H ⧸ Y₀) = ((h⁻¹ : H) : H ⧸ Y₀)) at h3
    rw [mul_one, QuotientGroup.eq] at h3
    set w : H := ((y₁ * y₂⁻¹ : Y) : H)
    refine ⟨(w⁻¹ * h⁻¹)⁻¹, Y₀.inv_mem h3, w⁻¹, Y.inv_mem (y₁ * y₂⁻¹).2, by group⟩
  · -- `Y` fixes `x₀`, so it lies in a conjugate of `Y₀`
    right
    have hle' : p ≤ (orbit Y x₀)ᶜ.ncard := Nat.le_of_dvd h0 hdvd
    have horb : (orbit Y x₀).ncard = 1 := by omega
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp horb
    have hfixY : ∀ y : Y, y • x₀ = x₀ := by
      intro y
      have e1 : y • x₀ ∈ orbit Y x₀ := mem_orbit x₀ y
      have e2 : x₀ ∈ orbit Y x₀ := mem_orbit_self x₀
      rw [ha, Set.mem_singleton_iff] at e1 e2
      exact e1.trans e2.symm
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective x₀
    have hle : Y.map ((MulAut.conj g⁻¹ : H ≃* H) : H →* H) ≤ Y₀ := by
      rintro _ ⟨y, hy, rfl⟩
      have h := hfixY ⟨y, hy⟩
      change (((y * g : H) : H ⧸ Y₀) = (g : H ⧸ Y₀)) at h
      rw [QuotientGroup.eq] at h
      change g⁻¹ * y * g⁻¹⁻¹ ∈ Y₀
      have e : g⁻¹ * y * g⁻¹⁻¹ = ((y * g)⁻¹ * g)⁻¹ := by group
      rw [e]
      exact Y₀.inv_mem h
    have := Subgroup.index_dvd_of_le hle
    rwa [hY₀, Subgroup.index_map_equiv] at this
end Erdos274.ExactEight
