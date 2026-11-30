-- Prove2me | solution 1 for RSGPaper.thm_6_1_coarse_forms
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-29T05:34:44.182281+00:00
-- url     : https://prove2.me/submissions/fe86ff24-3694-4088-a879-3e8a2076c7b6

import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.GroupTheory.Subgroup.Simple
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.Order.SupIndep
import Mathlib.Tactic.Group
import Definitions.hex_c8.hex_d3.Def_rsg_paper_primitive
import Theorems.hex_f4.hex_37.Thm_RSGPaper_thm_3_2_supporting_subgroup_criterion
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.GroupTheory.NoncommPiCoprod
import Theorems.hex_45.hex_9f.Thm_RSGPaper_thm_6_1_socle
import Mathlib.Algebra.Module.ZMod
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Commutator
import Mathlib.Tactic.Abel

-- ===== Work_MinNormal =====

set_option autoImplicit false

/-! Structure of minimal normal subgroups of finite groups (relative form).

Standard; see D. J. S. Robinson, *A Course in the Theory of Groups* (2nd ed.), Chapter 3,
and Encyclopedia of Mathematics, "Minimal normal subgroup". -/

namespace MinNormal

variable {Γ : Type} [Group Γ]

/-- `M` is a minimal nontrivial subgroup normalized by `H` (inside `H`). -/
def IsMinNormal (M H : Subgroup Γ) : Prop :=
  M ≤ H ∧ M ≠ ⊥ ∧ (∀ h ∈ H, ∀ m ∈ M, h * m * h⁻¹ ∈ M) ∧
    ∀ K : Subgroup Γ, K ≤ M → K ≠ ⊥ → (∀ h ∈ H, ∀ k ∈ K, h * k * h⁻¹ ∈ K) → K = M

/-! ### The abelian case -/

theorem abelian_case [Finite Γ] {M H : Subgroup Γ} (hM : IsMinNormal M H)
    (hcomm : ∀ a ∈ M, ∀ b ∈ M, a * b = b * a) :
    ∃ p : ℕ, p.Prime ∧ ∀ m ∈ M, m ^ p = 1 := by
  obtain ⟨hMH, hM1, hMn, hMmin⟩ := hM
  have hcard : Nat.card M ≠ 1 := by
    intro h
    exact hM1 (Subgroup.eq_bot_of_card_eq M h)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hcard
  haveI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card' (G := M) p hpd
  let K : Subgroup Γ :=
    { carrier := {m | m ∈ M ∧ m ^ p = 1}
      mul_mem' := fun {a b} ha hb => ⟨M.mul_mem ha.1 hb.1, by
        rw [(Commute.mul_pow (hcomm a ha.1 b hb.1)), ha.2, hb.2, one_mul]⟩
      one_mem' := ⟨M.one_mem, one_pow p⟩
      inv_mem' := fun {a} ha => ⟨M.inv_mem ha.1, by rw [inv_pow, ha.2, inv_one]⟩ }
  have hKM : K ≤ M := fun _ h => h.1
  have hK1 : K ≠ ⊥ := by
    intro hb
    have hxK : (x : Γ) ∈ K := ⟨x.property, by
      have := pow_orderOf_eq_one x
      rw [hx] at this
      exact congrArg Subtype.val this⟩
    rw [hb, Subgroup.mem_bot] at hxK
    have : x = 1 := Subtype.ext hxK
    rw [this, orderOf_one] at hx
    exact hp.one_lt.ne hx
  have hKn : ∀ h ∈ H, ∀ k ∈ K, h * k * h⁻¹ ∈ K := by
    intro h hh k hk
    refine ⟨hMn h hh k hk.1, ?_⟩
    rw [conj_pow, hk.2]; group
  have := hMmin K hKM hK1 hKn
  refine ⟨p, hp, fun m hm => ?_⟩
  rw [← this] at hm
  exact hm.2

/-! ### Conjugate subgroups -/

/-- The conjugate `g K g⁻¹`. -/
def conjSub (g : Γ) (K : Subgroup Γ) : Subgroup Γ := K.map (MulAut.conj g).toMonoidHom

lemma mem_conjSub {g x : Γ} {K : Subgroup Γ} : x ∈ conjSub g K ↔ g⁻¹ * x * g ∈ K := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    have : g⁻¹ * (g * y * g⁻¹) * g = y := by group
    show g⁻¹ * (g * y * g⁻¹) * g ∈ K
    rw [this]
    exact hy
  · intro h
    refine ⟨g⁻¹ * x * g, h, ?_⟩
    show g * (g⁻¹ * x * g) * g⁻¹ = x
    group

lemma conjSub_conjSub (g g' : Γ) (K : Subgroup Γ) :
    conjSub g (conjSub g' K) = conjSub (g * g') K := by
  ext x
  simp only [mem_conjSub]
  constructor <;> intro h <;> convert h using 1 <;> group

lemma conjSub_one (K : Subgroup Γ) : conjSub 1 K = K := by
  ext x; simp [mem_conjSub]

/-- `A` is normalized by `M`. -/
def Normalized (A M : Subgroup Γ) : Prop := ∀ m ∈ M, ∀ a ∈ A, m * a * m⁻¹ ∈ A

lemma conj_normalized {A M H : Subgroup Γ} (hMn : ∀ h ∈ H, ∀ m ∈ M, h * m * h⁻¹ ∈ M)
    (hA : Normalized A M) {g : Γ} (hg : g ∈ H) : Normalized (conjSub g A) M := by
  intro m hm x hx
  rw [mem_conjSub] at hx ⊢
  have hm' : g⁻¹ * m * g ∈ M := by
    have := hMn g⁻¹ (H.inv_mem hg) m hm
    simpa using this
  have := hA _ hm' _ hx
  convert this using 1
  group

lemma conj_le {A M H : Subgroup Γ} (hMn : ∀ h ∈ H, ∀ m ∈ M, h * m * h⁻¹ ∈ M)
    (hAM : A ≤ M) {g : Γ} (hg : g ∈ H) : conjSub g A ≤ M := by
  intro x hx
  rw [mem_conjSub] at hx
  have := hMn g hg _ (hAM hx)
  convert this using 1
  group

lemma conjSub_ne_bot {A : Subgroup Γ} (hA : A ≠ ⊥) (g : Γ) : conjSub g A ≠ ⊥ := by
  intro h
  apply hA
  rw [eq_bot_iff]
  intro a ha
  have : g * a * g⁻¹ ∈ conjSub g A := by rw [mem_conjSub]; convert ha using 1; group
  rw [h, Subgroup.mem_bot] at this
  rw [Subgroup.mem_bot]
  calc a = g⁻¹ * (g * a * g⁻¹) * g := by group
    _ = 1 := by rw [this]; group

lemma conj_min {S M H : Subgroup Γ}
    (hMn : ∀ h ∈ H, ∀ m ∈ M, h * m * h⁻¹ ∈ M) (hS : IsMinNormal S M) {g : Γ} (hg : g ∈ H) :
    IsMinNormal (conjSub g S) M := by
  obtain ⟨hSM, hS1, hSn, hSmin⟩ := hS
  refine ⟨conj_le hMn hSM hg, conjSub_ne_bot hS1 g, conj_normalized hMn hSn hg, ?_⟩
  intro K hK hK1 hKn
  have hK' : conjSub g⁻¹ K ≤ S := by
    intro x hx
    rw [mem_conjSub, inv_inv] at hx
    have := hK hx
    rw [mem_conjSub] at this
    convert this using 1; group
  have := hSmin _ hK' (conjSub_ne_bot hK1 _) (conj_normalized hMn hKn (H.inv_mem hg))
  rw [← this, conjSub_conjSub, mul_inv_cancel, conjSub_one]

/-- Subgroups normalized by `M` that meet trivially commute elementwise. -/
lemma commute_of_disjoint {A B M : Subgroup Γ} (hA : Normalized A M) (hB : Normalized B M)
    (hAM : A ≤ M) (hBM : B ≤ M) (hd : A ⊓ B = ⊥) :
    ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := by
  intro a ha b hb
  have h1 : a * b * a⁻¹ * b⁻¹ ∈ A := by
    have := hA b (hBM hb) a⁻¹ (A.inv_mem ha)
    have := A.mul_mem ha this
    convert this using 1; group
  have h2 : a * b * a⁻¹ * b⁻¹ ∈ B := by
    have := hB a (hAM ha) b hb
    exact B.mul_mem this (B.inv_mem hb)
  have : a * b * a⁻¹ * b⁻¹ ∈ A ⊓ B := ⟨h1, h2⟩
  rw [hd, Subgroup.mem_bot] at this
  calc a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
    _ = b * a := by rw [this, one_mul]

/-- Distinct minimal `M`-normal subgroups meet trivially. -/
lemma inf_eq_bot_of_ne {A B M : Subgroup Γ} (hA : IsMinNormal A M) (hB : IsMinNormal B M)
    (hne : A ≠ B) : A ⊓ B = ⊥ := by
  by_contra h
  have hn : Normalized (A ⊓ B) M := fun m hm x hx => ⟨hA.2.2.1 m hm x hx.1, hB.2.2.1 m hm x hx.2⟩
  have h1 := hA.2.2.2 _ inf_le_left h hn
  have h2 := hB.2.2.2 _ inf_le_right h hn
  exact hne (h1.symm.trans h2)

/-- A subgroup generated by pairwise commuting elements is commutative. -/
lemma comm_of_closure {s : Set Γ} (hs : ∀ a ∈ s, ∀ b ∈ s, a * b = b * a) :
    ∀ a ∈ Subgroup.closure s, ∀ b ∈ Subgroup.closure s, a * b = b * a := by
  have h1 : Subgroup.closure s ≤ Subgroup.centralizer s := by
    rw [Subgroup.closure_le]
    intro a ha b hb
    exact hs b hb a ha
  have h2 : Subgroup.closure s ≤ Subgroup.centralizer (Subgroup.closure s : Set Γ) := by
    rw [Subgroup.closure_le]
    intro a ha b hb
    exact (h1 hb a ha).symm
  intro a ha b hb
  exact h2 hb a ha

lemma normalized_sup {M : Subgroup Γ} {ι : Sort*} {f : ι → Subgroup Γ}
    (hf : ∀ i, Normalized (f i) M) : Normalized (⨆ i, f i) M := by
  intro m hm x hx
  have hle : (⨆ i, f i) ≤ (⨆ i, f i).comap (MulAut.conj m).toMonoidHom := by
    apply iSup_le
    intro i y hy
    show m * y * m⁻¹ ∈ ⨆ i, f i
    exact Subgroup.mem_iSup_of_mem i (hf i m hm y hy)
  exact hle hx

/-- In the situation of the structure theorem, each member is a simple group. -/
lemma simple_of_factor {A M : Subgroup Γ} {𝒮 : Finset (Subgroup Γ)} (hA𝒮 : A ∈ 𝒮)
    (hA : IsMinNormal A M) (hsup : (⨆ B ∈ 𝒮, B) = M)
    (hcomm : ∀ B ∈ 𝒮, B ≠ A → ∀ b ∈ B, ∀ a ∈ A, b * a = a * b) : IsSimpleGroup A := by
  haveI : Nontrivial A := (Subgroup.nontrivial_iff_ne_bot A).mpr hA.2.1
  refine ⟨fun N hN => ?_⟩
  set N' := N.map A.subtype
  have hN'A : N' ≤ A := by rintro _ ⟨y, -, rfl⟩; exact y.property
  have hnorm : M ≤ Subgroup.normalizer N' := by
    rw [← hsup]
    apply iSup₂_le
    intro B hB
    by_cases hBA : B = A
    · subst hBA
      intro b hb
      rw [Subgroup.mem_normalizer_iff]
      intro n
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨⟨b, hb⟩ * y * ⟨b, hb⟩⁻¹, hN.conj_mem y hy ⟨b, hb⟩, rfl⟩
      · rintro ⟨y, hy, hyeq⟩
        refine ⟨⟨b, hb⟩⁻¹ * y * ⟨b, hb⟩, ?_, ?_⟩
        · have := hN.conj_mem y hy ⟨b, hb⟩⁻¹
          simpa using this
        · show b⁻¹ * y.val * b = n
          rw [show (y : Γ) = b * n * b⁻¹ from hyeq]; group
    · intro b hb
      rw [Subgroup.mem_normalizer_iff]
      intro n
      constructor
      · intro hn
        have hc := hcomm B hB hBA b hb n (hN'A hn)
        rw [hc, mul_assoc, mul_inv_cancel, mul_one]; exact hn
      · intro hn
        have hc := hcomm B hB hBA b hb _ (hN'A hn)
        have : n = b * n * b⁻¹ := by
          calc n = b⁻¹ * ((b * n * b⁻¹) * b) := by group
            _ = b⁻¹ * (b * (b * n * b⁻¹)) := by rw [hc]
            _ = b * n * b⁻¹ := by group
        rw [this]; exact hn
  have hN'n : Normalized N' M := fun m hm n hn =>
    (Subgroup.mem_normalizer_iff.mp (hnorm hm) n).mp hn
  by_cases hb : N' = ⊥
  · left
    rw [eq_bot_iff]
    intro y hy
    have : (y : Γ) ∈ N' := ⟨y, hy, rfl⟩
    rw [hb, Subgroup.mem_bot] at this
    exact (Subgroup.mem_bot).mpr (Subtype.ext this)
  · right
    have hEq := hA.2.2.2 N' hN'A hb hN'n
    rw [eq_top_iff]
    intro y _
    have : (y : Γ) ∈ N' := by rw [hEq]; exact y.property
    obtain ⟨z, hz, hzy⟩ := this
    have : z = y := Subtype.ext hzy
    rwa [← this]

/-- **Nonabelian minimal normal subgroups.** `M` is the internal direct product of the
`H`-conjugates of one nonabelian simple subgroup, and these are exactly the minimal normal
subgroups of `M`. -/
theorem nonabelian_case [Finite Γ] {M H : Subgroup Γ} (hM : IsMinNormal M H)
    (hna : ∃ a ∈ M, ∃ b ∈ M, a * b ≠ b * a) :
    ∃ 𝒮 : Finset (Subgroup Γ),
      (∀ A ∈ 𝒮, IsMinNormal A M ∧ IsSimpleGroup A ∧ ∃ a ∈ A, ∃ b ∈ A, a * b ≠ b * a) ∧
      (∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ≠ B → ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) ∧
      iSupIndep (fun A : 𝒮 => (A : Subgroup Γ)) ∧
      (⨆ A ∈ 𝒮, A) = M ∧
      (∀ h ∈ H, ∀ A ∈ 𝒮, conjSub h A ∈ 𝒮) ∧
      (∀ A ∈ 𝒮, ∀ B ∈ 𝒮, ∃ h ∈ H, conjSub h A = B) ∧
      (∀ K : Subgroup Γ, IsMinNormal K M → K ∈ 𝒮) := by
  classical
  obtain ⟨hMH, hM1, hMn, hMmin⟩ := hM
  have hMself : Normalized M M := fun m hm a ha => M.mul_mem (M.mul_mem hm ha) (M.inv_mem hm)
  -- a smallest nontrivial `M`-normal subgroup of `M`
  have hex : ∃ n, ∃ K : Subgroup Γ, K ≤ M ∧ K ≠ ⊥ ∧ Normalized K M ∧ Nat.card K = n :=
    ⟨_, M, le_rfl, hM1, hMself, rfl⟩
  obtain ⟨S, hSM, hS1, hSn, hScard⟩ := Nat.find_spec hex
  have hSmin : IsMinNormal S M := by
    refine ⟨hSM, hS1, hSn, fun K hKS hK1 hKn => ?_⟩
    have h1 := Nat.find_min' hex ⟨K, hKS.trans hSM, hK1, hKn, rfl⟩
    exact Subgroup.eq_of_le_of_card_ge hKS (by omega)
  haveI : Fintype H := Fintype.ofFinite H
  let 𝒮 : Finset (Subgroup Γ) := Finset.univ.image (fun h : H => conjSub h.val S)
  have hmem : ∀ A, A ∈ 𝒮 ↔ ∃ h ∈ H, conjSub h S = A := by
    intro A
    simp only [𝒮, Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨h, hh⟩ => ⟨h.val, h.property, hh⟩, fun ⟨h, hh, e⟩ => ⟨⟨h, hh⟩, e⟩⟩
  have hS𝒮 : S ∈ 𝒮 := (hmem S).mpr ⟨1, H.one_mem, conjSub_one S⟩
  have hminA : ∀ A ∈ 𝒮, IsMinNormal A M := by
    intro A hA
    obtain ⟨h, hh, rfl⟩ := (hmem A).mp hA
    exact conj_min hMn hSmin hh
  have hcommAB : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ≠ B → ∀ a ∈ A, ∀ b ∈ B, a * b = b * a := by
    intro A hA B hB hne
    exact commute_of_disjoint (hminA A hA).2.2.1 (hminA B hB).2.2.1 (hminA A hA).1
      (hminA B hB).1 (inf_eq_bot_of_ne (hminA A hA) (hminA B hB) hne)
  have hsupM : (⨆ A ∈ 𝒮, A) = M := by
    set U := ⨆ A ∈ 𝒮, A
    have hUM : U ≤ M := iSup₂_le fun A hA => (hminA A hA).1
    have hSU : S ≤ U := le_iSup₂_of_le S hS𝒮 le_rfl
    have hU1 : U ≠ ⊥ := fun h => hS1 (le_bot_iff.mp (h ▸ hSU))
    have hUn : ∀ h ∈ H, ∀ u ∈ U, h * u * h⁻¹ ∈ U := by
      intro h hh u hu
      have hle : U ≤ U.comap (MulAut.conj h).toMonoidHom := by
        apply iSup₂_le
        intro A hA y hy
        show h * y * h⁻¹ ∈ U
        obtain ⟨h', hh', rfl⟩ := (hmem A).mp hA
        have hc : conjSub (h * h') S ∈ 𝒮 := (hmem _).mpr ⟨_, H.mul_mem hh hh', rfl⟩
        have hle' : conjSub (h * h') S ≤ U := le_iSup₂_of_le _ hc le_rfl
        apply hle'
        rw [← conjSub_conjSub, mem_conjSub]
        convert hy using 1; group
      exact hle hu
    exact hMmin U hUM hU1 hUn
  -- `S` is nonabelian
  have hSna : ∃ a ∈ S, ∃ b ∈ S, a * b ≠ b * a := by
    by_contra hab
    push Not at hab
    obtain ⟨a, ha, b, hb, hne⟩ := hna
    apply hne
    have hAc : ∀ A ∈ 𝒮, ∀ x ∈ A, ∀ y ∈ A, x * y = y * x := by
      intro A hA x hx y hy
      obtain ⟨h, -, rfl⟩ := (hmem A).mp hA
      rw [mem_conjSub] at hx hy
      have := hab _ hx _ hy
      calc x * y = h * ((h⁻¹ * x * h) * (h⁻¹ * y * h)) * h⁻¹ := by group
        _ = h * ((h⁻¹ * y * h) * (h⁻¹ * x * h)) * h⁻¹ := by rw [this]
        _ = y * x := by group
    have hs : ∀ x ∈ ⋃ A ∈ 𝒮, (A : Set Γ), ∀ y ∈ ⋃ A ∈ 𝒮, (A : Set Γ), x * y = y * x := by
      intro x hx y hy
      simp only [Set.mem_iUnion, SetLike.mem_coe] at hx hy
      obtain ⟨A, hA, hxA⟩ := hx
      obtain ⟨B, hB, hyB⟩ := hy
      by_cases hAB : A = B
      · subst hAB; exact hAc A hA x hxA y hyB
      · exact hcommAB A hA B hB hAB x hxA y hyB
    have hcl : Subgroup.closure (⋃ A ∈ 𝒮, (A : Set Γ)) = M := by
      rw [← hsupM]; simp only [Subgroup.closure_iUnion, Subgroup.closure_eq]
    rw [← hcl] at ha hb
    exact comm_of_closure hs a ha b hb
  have hAna : ∀ A ∈ 𝒮, ∃ a ∈ A, ∃ b ∈ A, a * b ≠ b * a := by
    intro A hA
    obtain ⟨h, -, rfl⟩ := (hmem A).mp hA
    obtain ⟨a, ha, b, hb, hne⟩ := hSna
    refine ⟨h * a * h⁻¹, ?_, h * b * h⁻¹, ?_, ?_⟩
    · rw [mem_conjSub]; convert ha using 1; group
    · rw [mem_conjSub]; convert hb using 1; group
    · intro heq
      apply hne
      calc a * b = h⁻¹ * ((h * a * h⁻¹) * (h * b * h⁻¹)) * h := by group
        _ = h⁻¹ * ((h * b * h⁻¹) * (h * a * h⁻¹)) * h := by rw [heq]
        _ = b * a := by group
  have hindep : iSupIndep (fun A : 𝒮 => (A : Subgroup Γ)) := by
    intro i
    rw [disjoint_iff]
    set O := ⨆ (j : 𝒮) (_ : j ≠ i), (j : Subgroup Γ)
    have hOn : Normalized O M :=
      normalized_sup (fun j => normalized_sup (fun _ => (hminA j j.2).2.2.1))
    have hcent : O ≤ Subgroup.centralizer ((i : Subgroup Γ) : Set Γ) := by
      apply iSup₂_le
      intro j hj y hy
      rw [Subgroup.mem_centralizer_iff]
      intro x hx
      have hne : (i : Subgroup Γ) ≠ j := fun h => hj (Subtype.ext h.symm)
      exact hcommAB i i.2 j j.2 hne x hx y hy
    by_contra hD
    have hDi := (hminA i i.2).2.2.2 (i ⊓ O) inf_le_left hD
      (fun m hm x hx => ⟨(hminA i i.2).2.2.1 m hm x hx.1, hOn m hm x hx.2⟩)
    have hiO : (i : Subgroup Γ) ≤ O := by rw [← hDi]; exact inf_le_right
    obtain ⟨a, ha, b, hb, hne⟩ := hAna i i.2
    exact hne (Subgroup.mem_centralizer_iff.mp (hcent (hiO hb)) a ha)
  refine ⟨𝒮, fun A hA => ⟨hminA A hA, simple_of_factor hA (hminA A hA) hsupM
      (fun B hB hBA b hb a ha => hcommAB B hB A hA hBA b hb a ha), hAna A hA⟩,
    hcommAB, hindep, hsupM, ?_, ?_, ?_⟩
  · intro h hh A hA
    obtain ⟨h', hh', rfl⟩ := (hmem A).mp hA
    exact (hmem _).mpr ⟨h * h', H.mul_mem hh hh', (conjSub_conjSub h h' S).symm⟩
  · intro A hA B hB
    obtain ⟨h₁, hh₁, rfl⟩ := (hmem A).mp hA
    obtain ⟨h₂, hh₂, rfl⟩ := (hmem B).mp hB
    refine ⟨h₂ * h₁⁻¹, H.mul_mem hh₂ (H.inv_mem hh₁), ?_⟩
    rw [conjSub_conjSub, inv_mul_cancel_right]
  · intro K hK
    by_contra hK𝒮
    have hdisj : ∀ A ∈ 𝒮, K ⊓ A = ⊥ := by
      intro A hA
      by_contra h
      have hn : Normalized (K ⊓ A) M :=
        fun m hm x hx => ⟨hK.2.2.1 m hm x hx.1, (hminA A hA).2.2.1 m hm x hx.2⟩
      have hKA := hK.2.2.2 _ inf_le_left h hn
      have hKle : K ≤ A := by rw [← hKA]; exact inf_le_right
      have := (hminA A hA).2.2.2 K hKle hK.2.1 hK.2.2.1
      exact hK𝒮 (this ▸ hA)
    have hMc : M ≤ Subgroup.centralizer (K : Set Γ) := by
      rw [← hsupM]
      apply iSup₂_le
      intro A hA a ha
      rw [Subgroup.mem_centralizer_iff]
      intro k hk
      exact commute_of_disjoint hK.2.2.1 (hminA A hA).2.2.1 hK.1 (hminA A hA).1 (hdisj A hA)
        k hk a ha
    let Z : Subgroup Γ := Subgroup.centralizer (M : Set Γ) ⊓ M
    have hZn : ∀ h ∈ H, ∀ z ∈ Z, h * z * h⁻¹ ∈ Z := by
      intro h hh z hz
      refine ⟨?_, hMn h hh z hz.2⟩
      show h * z * h⁻¹ ∈ Subgroup.centralizer (M : Set Γ)
      rw [Subgroup.mem_centralizer_iff]
      intro m hm
      have hm' : h⁻¹ * m * h ∈ M := by simpa using hMn h⁻¹ (H.inv_mem hh) m hm
      have hc := Subgroup.mem_centralizer_iff.mp hz.1 _ hm'
      calc m * (h * z * h⁻¹) = h * ((h⁻¹ * m * h) * z) * h⁻¹ := by group
        _ = h * (z * (h⁻¹ * m * h)) * h⁻¹ := by rw [hc]
        _ = h * z * h⁻¹ * m := by group
    have hZM : Z ≠ M := by
      intro hZ
      obtain ⟨a, ha, b, hb, hne⟩ := hna
      have : b ∈ Z := hZ ▸ hb
      exact hne (Subgroup.mem_centralizer_iff.mp this.1 a ha)
    have hZ : Z = ⊥ := by
      by_contra h
      exact hZM (hMmin Z inf_le_right h hZn)
    apply hK.2.1
    rw [eq_bot_iff, ← hZ]
    intro k hk
    refine ⟨Subgroup.mem_centralizer_iff.mpr (fun m hm => ?_), hK.1 hk⟩
    exact (Subgroup.mem_centralizer_iff.mp (hMc hm) k hk).symm

end MinNormal


-- ===== Work_PrimHelpers =====

open RSGRecognition

set_option autoImplicit false

namespace RSGPaper.PrimH

open RSGPaper

variable {V : Type} [Finite V] {G : SimpleGraph V} {σ : Index G → GraphAut G}

lemma witness_le_aut (σ : Index G → GraphAut G) :
    witnessGroup G IndexKind.full σ ≤ GraphAut G :=
  (Subgroup.closure_le _).mpr (by rintro _ ⟨a, rfl⟩; exact (σ a).property)

/-- Equivariance of vertex labels under the witness group. -/
lemma label_conj (hσ : IsSystem G IndexKind.full σ) {h : Equiv.Perm V}
    (hh : h ∈ witnessGroup G IndexKind.full σ) (x : V) :
    vertexLabel σ (h x) = h * vertexLabel σ x * h⁻¹ := by
  have hS := ((thm_3_2_supporting_subgroup_criterion G IndexKind.full).2.1 σ hσ).2
    ⟨h, witness_le_aut σ hh⟩ hh (.inl x)
  exact congrArg Subtype.val hS

lemma label_mem (x : V) : vertexLabel σ x ∈ witnessGroup G IndexKind.full σ :=
  Subgroup.subset_closure ⟨.inl x, rfl⟩

lemma label_sq (hσ : IsSystem G IndexKind.full σ) (x : V) :
    vertexLabel σ x * vertexLabel σ x = 1 := by
  have := (hσ.1 (.inl x)).1
  exact congrArg Subtype.val this

/-- A nontrivial normal subgroup of a primitive witness group is transitive. -/
lemma transitive_of_normal (hσ : IsPrimitiveSystem G σ) {K : Subgroup (Equiv.Perm V)}
    (hKW : K ≤ witnessGroup G IndexKind.full σ) (hK1 : K ≠ ⊥)
    (hKn : ∀ h ∈ witnessGroup G IndexKind.full σ, ∀ k ∈ K, h * k * h⁻¹ ∈ K) :
    ∀ x y : V, ∃ k ∈ K, k x = y := by
  classical
  set W := witnessGroup G IndexKind.full σ
  haveI : MulAction.IsPreprimitive W V := hσ.2
  let K' : Subgroup W := K.subgroupOf W
  haveI : K'.Normal := ⟨fun n hn g => by
    show (g * n * g⁻¹ : W).val ∈ K
    exact hKn g.val g.property n.val hn⟩
  obtain ⟨k, hk⟩ := Subgroup.ne_bot_iff_exists_ne_one.mp hK1
  have hk₀ : k.val ∈ K := k.property
  have hk₀1 : k.val ≠ 1 := fun h => hk (Subtype.ext h)
  set k₀ := k.val
  obtain ⟨a, ha⟩ : ∃ a, k₀ a ≠ a := by
    by_contra h
    push Not at h
    exact hk₀1 (Equiv.ext h)
  have hblock := MulAction.IsBlock.orbit_of_normal (G := W) (N := K') a
  have htriv := MulAction.IsPreprimitive.isTrivialBlock_of_isBlock hblock
  have hk₀' : (⟨⟨k₀, hKW hk₀⟩, hk₀⟩ : K') • a ∈ MulAction.orbit K' a := MulAction.mem_orbit _ _
  have huniv : MulAction.orbit K' a = Set.univ := by
    rcases htriv with hsub | huniv
    · exfalso
      exact ha (hsub hk₀' (MulAction.mem_orbit_self a))
    · exact huniv
  have hall : ∀ y, ∃ k ∈ K, k a = y := by
    intro y
    have : y ∈ MulAction.orbit K' a := by rw [huniv]; trivial
    obtain ⟨k, rfl⟩ := this
    exact ⟨k.val.val, k.property, rfl⟩
  intro x y
  obtain ⟨k₁, hk₁, rfl⟩ := hall x
  obtain ⟨k₂, hk₂, rfl⟩ := hall y
  exact ⟨k₂ * k₁⁻¹, K.mul_mem hk₂ (K.inv_mem hk₁), by simp⟩

/-- A normal transitive subgroup contains the displacement group. -/
lemma displacement_le (hσ : IsSystem G IndexKind.full σ) {K : Subgroup (Equiv.Perm V)}
    (hKW : K ≤ witnessGroup G IndexKind.full σ)
    (hKn : ∀ h ∈ witnessGroup G IndexKind.full σ, ∀ k ∈ K, h * k * h⁻¹ ∈ K) (o : V)
    (htr : ∀ x : V, ∃ k ∈ K, k o = x) :
    displacementGroup (vertexLabel σ) ≤ K := by
  rw [displacementGroup, Subgroup.closure_le]
  rintro _ ⟨⟨x, y⟩, rfl⟩
  obtain ⟨kx, hkx, rfl⟩ := htr x
  obtain ⟨ky, hky, rfl⟩ := htr y
  simp only
  rw [label_conj hσ (hKW hkx), label_conj hσ (hKW hky)]
  set s := vertexLabel σ o
  have hs : s⁻¹ = s := inv_eq_of_mul_eq_one_right (label_sq hσ o)
  have hmid : s * (kx⁻¹ * ky) * s⁻¹ ∈ K :=
    hKn s (label_mem o) _ (K.mul_mem (K.inv_mem hkx) hky)
  have : kx * s * kx⁻¹ * (ky * s * ky⁻¹) = kx * (s * (kx⁻¹ * ky) * s⁻¹) * ky⁻¹ := by
    rw [hs]; group
  rw [this]
  exact K.mul_mem (K.mul_mem hkx hmid) (K.inv_mem hky)

lemma displacement_le_W :
    displacementGroup (vertexLabel σ) ≤ witnessGroup G IndexKind.full σ := by
  rw [displacementGroup, Subgroup.closure_le]
  rintro _ ⟨⟨x, y⟩, rfl⟩
  exact Subgroup.mul_mem _ (label_mem x) (label_mem y)

lemma displacement_normal (hσ : IsSystem G IndexKind.full σ) :
    ∀ h ∈ witnessGroup G IndexKind.full σ, ∀ m ∈ displacementGroup (vertexLabel σ),
      h * m * h⁻¹ ∈ displacementGroup (vertexLabel σ) := by
  intro h hh m hm
  induction hm using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨⟨x, y⟩, rfl⟩ := hz
    have : h * (vertexLabel σ x * vertexLabel σ y) * h⁻¹ =
        vertexLabel σ (h x) * vertexLabel σ (h y) := by
      rw [label_conj hσ hh, label_conj hσ hh]; group
    rw [this]
    exact Subgroup.subset_closure ⟨(h x, h y), rfl⟩
  | one => simp
  | mul a b _ _ ha hb =>
    have : h * (a * b) * h⁻¹ = (h * a * h⁻¹) * (h * b * h⁻¹) := by group
    rw [this]; exact Subgroup.mul_mem _ ha hb
  | inv a _ ha =>
    have : h * a⁻¹ * h⁻¹ = (h * a * h⁻¹)⁻¹ := by group
    rw [this]; exact Subgroup.inv_mem _ ha

lemma displacement_ne_bot (hσ : IsSystem G IndexKind.full σ) (hedge : G.edgeSet.Nonempty) :
    displacementGroup (vertexLabel σ) ≠ ⊥ := by
  intro hbot
  obtain ⟨e, he⟩ := hedge
  induction e using Sym2.ind with
  | h u v =>
    have huv : G.Adj u v := he
    have hmem : vertexLabel σ u * vertexLabel σ v ∈ displacementGroup (vertexLabel σ) :=
      Subgroup.subset_closure ⟨(u, v), rfl⟩
    rw [hbot, Subgroup.mem_bot] at hmem
    have hsv := label_sq hσ v
    have heq : vertexLabel σ u = vertexLabel σ v := by
      calc vertexLabel σ u = vertexLabel σ u * vertexLabel σ v * vertexLabel σ v := by
            rw [mul_assoc, hsv, mul_one]
        _ = vertexLabel σ v := by rw [hmem, one_mul]
    obtain ⟨-, -, -, hmove⟩ := hσ.1 (.inl u)
    obtain ⟨-, -, hfix, -⟩ := hσ.1 (.inl v)
    apply hmove v huv
    change vertexLabel σ u v = v
    rw [heq]
    exact hfix


/-- The labels of the system lie in the displacement group's normalizer, and in particular
`N` is normalized by the root label. -/
lemma conj_root_mem (hσ : IsSystem G IndexKind.full σ) (o : V) {n : Equiv.Perm V}
    (hn : n ∈ displacementGroup (vertexLabel σ)) :
    vertexLabel σ o * n * (vertexLabel σ o)⁻¹ ∈ displacementGroup (vertexLabel σ) :=
  displacement_normal hσ _ (label_mem o) n hn

/-- The root stabilizer in the witness group is the centralizer of the root label. -/
lemma fix_iff_comm (hσ : IsPrimitiveSystem G σ) (hedge : G.edgeSet.Nonempty) (o : V)
    {h : Equiv.Perm V} (hh : h ∈ witnessGroup G IndexKind.full σ) :
    h o = o ↔ h * vertexLabel σ o = vertexLabel σ o * h := by
  classical
  set W := witnessGroup G IndexKind.full σ
  set s := vertexLabel σ o
  constructor
  · intro hfix
    have := label_conj hσ.1 hh o
    rw [hfix] at this
    calc h * s = h * s * h⁻¹ * h := by group
      _ = s * h := by rw [← this]
  · intro hcomm
    haveI : MulAction.IsPreprimitive W V := hσ.2
    haveI : Nontrivial V := by
      obtain ⟨e, he⟩ := hedge
      induction e using Sym2.ind with
      | h u v => exact ⟨⟨u, v, G.ne_of_adj he⟩⟩
    have hco := MulAction.IsPreprimitive.isCoatom_stabilizer_of_isPreprimitive (G := W) o
    let C : Subgroup W := Subgroup.centralizer {(⟨s, label_mem o⟩ : W)}
    have hle : MulAction.stabilizer W o ≤ C := by
      intro g hg
      rw [Subgroup.mem_centralizer_singleton_iff]
      have hg' : g.val o = o := hg
      apply Subtype.ext
      have := label_conj hσ.1 g.property o
      rw [hg'] at this
      show g.val * s = s * g.val
      calc g.val * s = g.val * s * g.val⁻¹ * g.val := by group
        _ = s * g.val := by rw [← this]
    rcases hco.le_iff.mp hle with hC | hC
    · -- `s` would be central, hence fix every point
      exfalso
      obtain ⟨-, hs1, -, -⟩ := hσ.1.1 (.inl o)
      apply hs1
      apply Subtype.ext
      apply Equiv.ext
      intro x
      obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq W o x
      have hgC : g ∈ C := by rw [hC]; trivial
      rw [Subgroup.mem_centralizer_singleton_iff] at hgC
      change s (g.val o) = g.val o
      have hso : s o = o := (hσ.1.1 (.inl o)).2.2.1
      have h2 : (g.val * s) o = (s * g.val) o := congrArg (fun k : W => k.val o) hgC
      simp only [Equiv.Perm.mul_apply, hso] at h2
      exact h2.symm
    · have hmem : (⟨h, hh⟩ : W) ∈ C := by
        rw [Subgroup.mem_centralizer_singleton_iff]
        exact Subtype.ext hcomm
      rw [hC] at hmem
      exact hmem

lemma conj_eq_iff {Γ : Type} [Group Γ] (s a : Γ) : s * a * s⁻¹ = a ↔ a * s = s * a := by
  constructor
  · intro h
    calc a * s = s * a * s⁻¹ * s := by rw [h]
      _ = s * a := by group
  · intro h
    calc s * a * s⁻¹ = a * s * s⁻¹ := by rw [h]
      _ = a := by group

/-- Inside `N`, `n o = m o` iff `n⁻¹ m` commutes with the root label. -/
lemma orbit_eq_iff (hσ : IsPrimitiveSystem G σ) (hedge : G.edgeSet.Nonempty) (o : V)
    {n m : Equiv.Perm V} (hn : n ∈ displacementGroup (vertexLabel σ))
    (hm : m ∈ displacementGroup (vertexLabel σ)) :
    n o = m o ↔ vertexLabel σ o * (n⁻¹ * m) * (vertexLabel σ o)⁻¹ = n⁻¹ * m := by
  have hnm : n⁻¹ * m ∈ witnessGroup G IndexKind.full σ :=
    displacement_le_W (Subgroup.mul_mem _ (Subgroup.inv_mem _ hn) hm)
  rw [conj_eq_iff, ← fix_iff_comm hσ hedge o hnm]
  constructor
  · intro h
    show n⁻¹ (m o) = o
    rw [← h]; exact n.symm_apply_apply o
  · intro h
    have h' : n⁻¹ (m o) = o := h
    calc n o = n (n⁻¹ (m o)) := by rw [h']
      _ = m o := n.apply_symm_apply _

/-- The vertex operation in the coset model. -/
lemma op_coset (hσ : IsSystem G IndexKind.full σ) (o : V) {n m : Equiv.Perm V}
    (hn : n ∈ witnessGroup G IndexKind.full σ) :
    vertexOp σ (n o) (m o) = (n * (vertexLabel σ o * (n⁻¹ * m) * (vertexLabel σ o)⁻¹)) o := by
  have hso : (vertexLabel σ o)⁻¹ o = o := by
    have : vertexLabel σ o o = o := (hσ.1 (.inl o)).2.2.1
    rw [Equiv.Perm.inv_eq_iff_eq]
    exact this.symm
  show vertexLabel σ (n o) (m o) = _
  rw [label_conj hσ hn o]
  simp only [Equiv.Perm.mul_apply, hso]

end RSGPaper.PrimH


-- ===== Work_Coords =====

set_option autoImplicit false

/-! Coordinates for an internal direct product of pairwise commuting independent subgroups. -/

namespace MinNormal.Coords

open MinNormal

variable {Γ : Type} [Group Γ] {ι : Type} [Fintype ι] [DecidableEq ι]
  (F : ι → Subgroup Γ)
  (hcomm : Pairwise fun i j : ι => ∀ x y : Γ, x ∈ F i → y ∈ F j → Commute x y)
  (hind : iSupIndep F)

/-- The multiplication map `∏ F i → Γ`. -/
noncomputable def Φ : (∀ i, F i) →* Γ := Subgroup.noncommPiCoprod hcomm

include hind in
lemma Φ_inj : Function.Injective (Φ F hcomm) :=
  Subgroup.injective_noncommPiCoprod_of_iSupIndep hind

lemma Φ_range : (Φ F hcomm).range = ⨆ i, F i := Subgroup.noncommPiCoprod_range

/-- The coordinates of an element of `⨆ F i`. -/
noncomputable def coords (n : Γ) : ∀ i, F i := Function.invFun (Φ F hcomm) n

lemma Φ_coords {n : Γ} (hn : n ∈ ⨆ i, F i) : Φ F hcomm (coords F hcomm n) = n := by
  rw [← Φ_range F hcomm] at hn
  obtain ⟨f, rfl⟩ := hn
  exact Function.invFun_eq ⟨f, rfl⟩

include hind in
lemma coords_Φ (f : ∀ i, F i) : coords F hcomm (Φ F hcomm f) = f :=
  Function.leftInverse_invFun (Φ_inj F hcomm hind) f

lemma Φ_mem (f : ∀ i, F i) : Φ F hcomm f ∈ ⨆ i, F i := by
  rw [← Φ_range F hcomm]; exact ⟨f, rfl⟩

include hind in
lemma coords_mul {n m : Γ} (hn : n ∈ ⨆ i, F i) (hm : m ∈ ⨆ i, F i) :
    coords F hcomm (n * m) = coords F hcomm n * coords F hcomm m := by
  apply Φ_inj F hcomm hind
  rw [Φ_coords F hcomm ((⨆ i, F i).mul_mem hn hm), map_mul, Φ_coords F hcomm hn,
    Φ_coords F hcomm hm]

include hind in
lemma coords_inv {n : Γ} (hn : n ∈ ⨆ i, F i) :
    coords F hcomm n⁻¹ = (coords F hcomm n)⁻¹ := by
  apply Φ_inj F hcomm hind
  rw [Φ_coords F hcomm ((⨆ i, F i).inv_mem hn), map_inv, Φ_coords F hcomm hn]

include hind in
/-- An element of a single factor has a single nonzero coordinate. -/
lemma coords_single {i : ι} {t : Γ} (ht : t ∈ F i) :
    coords F hcomm t = Pi.mulSingle i ⟨t, ht⟩ := by
  apply Φ_inj F hcomm hind
  rw [Φ_coords F hcomm (Subgroup.mem_iSup_of_mem i ht)]
  exact (Subgroup.noncommPiCoprod_mulSingle i ⟨t, ht⟩).symm

/-- Conjugation by `s` restricted to a factor it normalizes. -/
def conjOn (s : Γ) {K : Subgroup Γ} (hK : conjSub s K = K) : K →* K where
  toFun t := ⟨s * t * s⁻¹, by
    have : s * t * s⁻¹ ∈ conjSub s K := by rw [mem_conjSub]; convert t.property using 1; group
    rwa [hK] at this⟩
  map_one' := Subtype.ext (by simp)
  map_mul' a b := Subtype.ext (by simp only [Subgroup.coe_mul]; group)

include hind in
/-- Conjugation by an element normalizing every factor acts coordinatewise. -/
lemma coords_conj (s : Γ) (hs : ∀ i, conjSub s (F i) = F i) {n : Γ} (hn : n ∈ ⨆ i, F i) :
    ∀ i, coords F hcomm (s * n * s⁻¹) i = conjOn s (hs i) (coords F hcomm n i) := by
  have key : (MulAut.conj s).toMonoidHom.comp (Φ F hcomm) =
      (Φ F hcomm).comp (Pi.monoidHom fun i => (conjOn s (hs i)).comp (Pi.evalMonoidHom _ i)) := by
    apply MonoidHom.pi_ext
    intro i y
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    have h1 : Φ F hcomm (Pi.mulSingle i y) = y := Subgroup.noncommPiCoprod_mulSingle i y
    rw [h1]
    have h2 : (Pi.monoidHom fun j => (conjOn s (hs j)).comp (Pi.evalMonoidHom _ j))
        (Pi.mulSingle i y) = Pi.mulSingle i (conjOn s (hs i) y) := by
      funext j
      by_cases hij : j = i
      · subst hij
        show conjOn s (hs j) ((Pi.mulSingle j y : ∀ k, F k) j) =
          (Pi.mulSingle j (conjOn s (hs j) y) : ∀ k, F k) j
        rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
      · show conjOn s (hs j) ((Pi.mulSingle i y : ∀ k, F k) j) =
          (Pi.mulSingle i (conjOn s (hs i) y) : ∀ k, F k) j
        rw [Pi.mulSingle_eq_of_ne hij, Pi.mulSingle_eq_of_ne hij, map_one]
    rw [h2]
    have h3 : Φ F hcomm (Pi.mulSingle i (conjOn s (hs i) y)) = conjOn s (hs i) y :=
      Subgroup.noncommPiCoprod_mulSingle i _
    rw [h3]
    rfl
  have h := congrArg (fun φ => φ (coords F hcomm n)) key
  simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    Φ_coords F hcomm hn] at h
  rw [h, coords_Φ F hcomm hind]
  intro i
  rfl

include hind in
/-- Conjugation by `n` on a factor is conjugation by its coordinate there. -/
lemma conj_eq_coord {n : Γ} (hn : n ∈ ⨆ i, F i) {i : ι} {z : Γ} (hz : z ∈ F i) :
    n * z * n⁻¹ = (coords F hcomm n i : Γ) * z * (coords F hcomm n i : Γ)⁻¹ := by
  set f := coords F hcomm n
  let g : ∀ j, F j := (Pi.mulSingle i (f i))⁻¹ * f
  have hgi : g i = 1 := by simp [g]
  have hf : f = Pi.mulSingle i (f i) * g := by simp [g]
  have hcom : Commute z (Φ F hcomm g) := by
    rw [show Φ F hcomm g = Finset.noncommProd Finset.univ (fun j => (g j : Γ))
      (fun j _ k _ h => hcomm h _ _ (g j).prop (g k).prop) from
      Subgroup.noncommPiCoprod_apply hcomm g]
    apply Finset.noncommProd_commute
    intro j _
    by_cases hj : j = i
    · subst hj; rw [hgi]; exact Commute.one_right z
    · exact (hcomm (Ne.symm hj) z (g j) hz (g j).prop)
  have hΦs : Φ F hcomm (Pi.mulSingle i (f i)) = f i := Subgroup.noncommPiCoprod_mulSingle i (f i)
  have hfg : Φ F hcomm f = Φ F hcomm (Pi.mulSingle i (f i)) * Φ F hcomm g := by
    rw [← map_mul]; congr 1
  have hn' : n = (f i : Γ) * Φ F hcomm g := by
    rw [← (Φ_coords F hcomm hn : Φ F hcomm f = n), hfg, hΦs]
  rw [hn']
  calc (f i : Γ) * Φ F hcomm g * z * ((f i : Γ) * Φ F hcomm g)⁻¹
      = (f i : Γ) * (Φ F hcomm g * z) * (Φ F hcomm g)⁻¹ * (f i : Γ)⁻¹ := by group
    _ = (f i : Γ) * (z * Φ F hcomm g) * (Φ F hcomm g)⁻¹ * (f i : Γ)⁻¹ := by rw [← hcom.eq]
    _ = (f i : Γ) * z * (f i : Γ)⁻¹ := by group

end MinNormal.Coords


-- ===== Work_CoarseNA =====

open RSGRecognition

set_option autoImplicit false

namespace RSGPaper.CoarseNA

open RSGPaper RSGPaper.PrimH MinNormal

variable {Γ : Type} [Group Γ]

lemma conjSub_eq_of_normalized {K M : Subgroup Γ} (hK : Normalized K M) {n : Γ} (hn : n ∈ M) :
    conjSub n K = K := by
  ext x
  rw [mem_conjSub]
  constructor
  · intro hx
    have := hK n hn _ hx
    convert this using 1; group
  · intro hx
    have := hK n⁻¹ (M.inv_mem hn) x hx
    convert this using 1; group

section System

variable {V : Type} [Finite V] {G : SimpleGraph V} {σ : Index G → GraphAut G}

/-- `W = N · W_o`. -/
lemma W_split (hσ : IsPrimitiveSystem G σ) (hedge : G.edgeSet.Nonempty) (o : V)
    {w : Equiv.Perm V} (hw : w ∈ witnessGroup G IndexKind.full σ) :
    ∃ n ∈ displacementGroup (vertexLabel σ), ∃ h ∈ witnessGroup G IndexKind.full σ,
      h o = o ∧ w = n * h := by
  have htr := transitive_of_normal hσ displacement_le_W (displacement_ne_bot hσ.1 hedge)
    (displacement_normal hσ.1)
  obtain ⟨n, hn, hno⟩ := htr o (w o)
  refine ⟨n, hn, n⁻¹ * w, Subgroup.mul_mem _ (Subgroup.inv_mem _ (displacement_le_W hn)) hw,
    ?_, by group⟩
  show n⁻¹ (w o) = o
  rw [← hno]
  exact n.symm_apply_apply o

variable (𝒮 : Finset (Subgroup (Equiv.Perm V)))

/-- The root stabilizer is transitive on the simple factors. -/
lemma Wo_trans (hσ : IsPrimitiveSystem G σ) (hedge : G.edgeSet.Nonempty) (o : V)
    (hfac : ∀ A ∈ 𝒮, IsMinNormal A (displacementGroup (vertexLabel σ)))
    (hinv : ∀ h ∈ witnessGroup G IndexKind.full σ, ∀ A ∈ 𝒮, conjSub h A ∈ 𝒮)
    (htrans : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, ∃ h ∈ witnessGroup G IndexKind.full σ, conjSub h A = B) :
    ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, ∃ h ∈ witnessGroup G IndexKind.full σ, h o = o ∧ conjSub h A = B := by
  intro A hA B hB
  obtain ⟨w, hw, hwAB⟩ := htrans A hA B hB
  obtain ⟨n, hn, h, hh, hho, rfl⟩ := W_split hσ hedge o hw
  refine ⟨h, hh, hho, ?_⟩
  rw [← conjSub_conjSub] at hwAB
  have hmem := hinv h hh A hA
  rw [conjSub_eq_of_normalized (hfac _ hmem).2.2.1 hn] at hwAB
  exact hwAB

/-- The root reflection fixes all factors or none. -/
lemma fix_dichotomy (hσ : IsPrimitiveSystem G σ) (hedge : G.edgeSet.Nonempty) (o : V)
    (hfac : ∀ A ∈ 𝒮, IsMinNormal A (displacementGroup (vertexLabel σ)))
    (hinv : ∀ h ∈ witnessGroup G IndexKind.full σ, ∀ A ∈ 𝒮, conjSub h A ∈ 𝒮)
    (htrans : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, ∃ h ∈ witnessGroup G IndexKind.full σ, conjSub h A = B) :
    (∀ A ∈ 𝒮, conjSub (vertexLabel σ o) A = A) ∨
      (∀ A ∈ 𝒮, conjSub (vertexLabel σ o) A ≠ A) := by
  by_contra hc
  push Not at hc
  obtain ⟨⟨B, hB, hBne⟩, ⟨A, hA, hAfix⟩⟩ := hc
  obtain ⟨h, hh, hho, rfl⟩ := Wo_trans 𝒮 hσ hedge o hfac hinv htrans A hA B hB
  apply hBne
  have hcomm := (fix_iff_comm hσ hedge o hh).mp hho
  rw [conjSub_conjSub, ← hcomm, ← conjSub_conjSub, hAfix]

end System

end RSGPaper.CoarseNA


-- ===== Work_CoarseAffine =====

open RSGRecognition

set_option autoImplicit false

namespace RSGPaper.CoarseA

open RSGPaper RSGPaper.PrimH

variable {V : Type} [Finite V] {G : SimpleGraph V} {σ : Index G → GraphAut G}

/-- **Abelian case of Theorem 6.1**: if the displacement group is abelian, the vertex
operation is the affine operation `2x - y` on `𝔽_p^d` with `p` odd and `d ≥ 1`. -/
theorem affine_case (hσ : IsPrimitiveSystem G σ) (hconn : G.Connected)
    (hedge : G.edgeSet.Nonempty)
    (hab : ∀ a ∈ displacementGroup (vertexLabel σ), ∀ b ∈ displacementGroup (vertexLabel σ),
      a * b = b * a) :
    FormAffine (vertexOp σ) := by
  classical
  obtain ⟨o⟩ := hconn.nonempty
  set N := displacementGroup (vertexLabel σ) with hNdef
  set s := vertexLabel σ o with hsdef
  have hN := (thm_6_1_socle G hconn hedge σ hσ).1
  obtain ⟨p, hp, hpow⟩ := MinNormal.abelian_case (M := N)
    (H := witnessGroup G IndexKind.full σ) hN hab
  have htr := transitive_of_normal hσ displacement_le_W (displacement_ne_bot hσ.1 hedge)
    (displacement_normal hσ.1)
  have hs2 : s * s = 1 := label_sq hσ.1 o
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
  -- regularity
  have hreg : ∀ n ∈ N, n o = o → n = 1 := by
    intro n hn hno
    apply Equiv.ext
    intro x
    obtain ⟨m, hm, rfl⟩ := htr o x
    show n (m o) = m o
    have : n * m = m * n := hab n hn m hm
    have h2 : (n * m) o = (m * n) o := by rw [this]
    simp only [Equiv.Perm.mul_apply, hno] at h2
    exact h2
  -- the root reflection inverts `N`
  have hθ : ∀ n ∈ N, s * n * s⁻¹ = n⁻¹ := by
    intro n hn
    have hsn : s * n * s⁻¹ ∈ N := conj_root_mem hσ.1 o hn
    set w := n * (s * n * s⁻¹)
    have hw : w ∈ N := N.mul_mem hn hsn
    have hfix : s * (1⁻¹ * w) * s⁻¹ = 1⁻¹ * w := by
      simp only [inv_one, one_mul, w]
      calc s * (n * (s * n * s⁻¹)) * s⁻¹ = (s * n * s⁻¹) * ((s * s) * n * (s⁻¹ * s⁻¹)) := by
            group
        _ = (s * n * s⁻¹) * n := by rw [← mul_inv_rev, hs2]; group
        _ = n * (s * n * s⁻¹) := hab _ hsn n hn
    have h1 := (orbit_eq_iff hσ hedge o N.one_mem hw).mpr hfix
    have hw1 := hreg w hw h1.symm
    calc s * n * s⁻¹ = n⁻¹ * w := by simp only [w]; group
      _ = n⁻¹ := by rw [hw1, mul_one]
  -- `p` is odd
  have hp2 : p ≠ 2 := by
    rintro rfl
    apply displacement_ne_bot hσ.1 hedge
    rw [eq_bot_iff]
    intro n hn
    rw [Subgroup.mem_bot]
    have hinv : n⁻¹ = n := inv_eq_of_mul_eq_one_right (by rw [← sq]; exact hpow n hn)
    have hfix : s * (1⁻¹ * n) * s⁻¹ = 1⁻¹ * n := by
      simp only [inv_one, one_mul]; rw [hθ n hn, hinv]
    exact hreg n hn ((orbit_eq_iff hσ hedge o N.one_mem hn).mpr hfix).symm
  -- `N` as an `𝔽_p`-vector space
  letI : CommGroup N :=
    { (inferInstance : Group N) with mul_comm := fun a b => Subtype.ext (hab a a.2 b b.2) }
  haveI : Fact p.Prime := ⟨hp⟩
  have hpA : ∀ x : Additive N, p • x = 0 := by
    intro x
    show Additive.ofMul (Additive.toMul x ^ p) = Additive.ofMul 1
    congr 1
    exact Subtype.ext (hpow _ (Additive.toMul x).property)
  letI : Module (ZMod p) (Additive N) := AddCommGroup.zmodModule hpA
  haveI hfin : Module.Finite (ZMod p) (Additive N) := Module.Finite.of_finite
  haveI hfree : Module.Free (ZMod p) (Additive N) := Module.Free.of_divisionRing _ _
  haveI : Nontrivial (Additive N) := by
    obtain ⟨n, hn1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).mp (displacement_ne_bot hσ.1 hedge)
    exact ⟨⟨Additive.ofMul n, 0, fun h => hn1 (Additive.ofMul.injective h)⟩⟩
  set d := Module.finrank (ZMod p) (Additive N)
  let B : Module.Basis (Fin d) (ZMod p) (Additive N) := by exact Module.finBasis (ZMod p) (Additive N)
  have hd : 1 ≤ d := by
    by_contra h0
    have hd0 : d = 0 := by omega
    obtain ⟨u, v, huv⟩ := exists_pair_ne (Additive N)
    apply huv
    apply B.equivFun.injective
    funext i
    exact absurd i.isLt (by omega)
  -- the orbit map is a bijection `N ≃ V`
  let ω : N → V := fun n => n.val o
  have hωinj : Function.Injective ω := by
    intro n m h
    have : (n⁻¹ * m : N).val o = o := by
      show n.val⁻¹ (m.val o) = o
      rw [show m.val o = n.val o from h.symm]
      exact n.val.symm_apply_apply o
    have := hreg _ (n⁻¹ * m).property this
    have h2 : n⁻¹ * m = 1 := Subtype.ext this
    calc n = n * (n⁻¹ * m) := by rw [h2, mul_one]
      _ = m := by group
  have hωsurj : Function.Surjective ω := by
    intro x
    obtain ⟨k, hk, rfl⟩ := htr o x
    exact ⟨⟨k, hk⟩, rfl⟩
  let ωe : N ≃ V := Equiv.ofBijective ω ⟨hωinj, hωsurj⟩
  let L : Additive N ≃ (Fin d → ZMod p) := B.equivFun.toEquiv
  have hL : ∀ u v : Additive N, L (2 • u - v) = 2 • L u - L v := fun u v => by
    show B.equivFun (2 • u - v) = 2 • B.equivFun u - B.equivFun v
    rw [map_sub, map_nsmul]
  let e : V ≃ (Fin d → ZMod p) := ωe.symm.trans (Additive.ofMul.trans L)
  have he : ∀ k : N, e (k.val o) = L (Additive.ofMul k) := by
    intro k
    show L (Additive.ofMul (ωe.symm (ωe k))) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨p, d, hp, hp2, hd, e, fun x y => ?_⟩
  obtain ⟨n, rfl⟩ := hωsurj x
  obtain ⟨m, rfl⟩ := hωsurj y
  have hop := op_coset hσ.1 o (m := m.val) (displacement_le_W n.property)
  have hnm : (n⁻¹ * m : N).val ∈ N := (n⁻¹ * m).property
  rw [show (n.val⁻¹ * m.val) = (n⁻¹ * m : N).val from rfl, hθ _ hnm] at hop
  have hval : n.val * (n⁻¹ * m : N).val⁻¹ = (n * (n⁻¹ * m)⁻¹ : N).val := rfl
  rw [hval] at hop
  show e (vertexOp σ (ω n) (ω m)) = 2 • e (ω n) - e (ω m)
  rw [show vertexOp σ (ω n) (ω m) = (n * (n⁻¹ * m)⁻¹ : N).val o from hop]
  rw [he, show ω n = n.val o from rfl, show ω m = m.val o from rfl, he, he]
  rw [show Additive.ofMul (n * (n⁻¹ * m)⁻¹) = 2 • Additive.ofMul n - Additive.ofMul m by
    simp only [ofMul_mul, ofMul_inv]; abel]
  exact hL _ _

end RSGPaper.CoarseA


-- ===== Work_CoarseClass =====

open RSGRecognition

set_option autoImplicit false

namespace RSGPaper.CoarseClass

open RSGPaper RSGPaper.PrimH RSGPaper.CoarseNA MinNormal MinNormal.Coords

/-! ### Pure group lemmas -/

section Pure

variable {T : Type} [Group T]

/-- The class operation is well defined on cosets of the fixed subgroup. -/
lemma classOp_wd (a : MulAut T) {t t' u u' : T}
    (ht : (t : T ⧸ fixedSubgroup a) = t') (hu : (u : T ⧸ fixedSubgroup a) = u') :
    ((t * a (t⁻¹ * u) : T) : T ⧸ fixedSubgroup a) = (t' * a (t'⁻¹ * u') : T) := by
  rw [QuotientGroup.eq] at ht hu ⊢
  have hc : a (t⁻¹ * t') = t⁻¹ * t' := ht
  have hd : a (u⁻¹ * u') = u⁻¹ * u' := hu
  have key : (t * a (t⁻¹ * u))⁻¹ * (t' * a (t'⁻¹ * u')) = u⁻¹ * u' := by
    have e1 : t' = t * (t⁻¹ * t') := by group
    have e2 : u' = u * (u⁻¹ * u') := by group
    generalize t⁻¹ * t' = c at hc e1
    generalize u⁻¹ * u' = d at hd e2
    subst e1 e2
    simp only [map_mul, map_inv, hc, hd]
    group
  show a ((t * a (t⁻¹ * u))⁻¹ * (t' * a (t'⁻¹ * u'))) = (t * a (t⁻¹ * u))⁻¹ * (t' * a (t'⁻¹ * u'))
  rw [key]
  exact hd

end Pure

/-! ### The root automorphism of a fixed factor -/

section Root

variable {Γ : Type} [Group Γ]

/-- Conjugation by an involution `s` normalizing `K`, as an automorphism of `K`. -/
def rootAut (s : Γ) (hs2 : s * s = 1) {K : Subgroup Γ} (hK : conjSub s K = K) : MulAut K where
  toFun := Coords.conjOn s hK
  invFun := Coords.conjOn s hK
  left_inv t := by
    apply Subtype.ext
    show s * (s * t * s⁻¹) * s⁻¹ = t
    have : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
    rw [this]
    calc s * (s * ↑t * s) * s = (s * s) * ↑t * (s * s) := by group
      _ = t := by rw [hs2]; group
  right_inv t := by
    apply Subtype.ext
    show s * (s * t * s⁻¹) * s⁻¹ = t
    have : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
    rw [this]
    calc s * (s * ↑t * s) * s = (s * s) * ↑t * (s * s) := by group
      _ = t := by rw [hs2]; group
  map_mul' := (Coords.conjOn s hK).map_mul

lemma rootAut_val (s : Γ) (hs2 : s * s = 1) {K : Subgroup Γ} (hK : conjSub s K = K) (t : K) :
    (rootAut s hs2 hK t : Γ) = s * t * s⁻¹ := rfl

lemma rootAut_sq (s : Γ) (hs2 : s * s = 1) {K : Subgroup Γ} (hK : conjSub s K = K) :
    rootAut s hs2 hK * rootAut s hs2 hK = 1 := by
  ext t
  exact congrArg Subtype.val ((rootAut s hs2 hK).left_inv t)

end Root

section Main

variable {V : Type} [Finite V] {G : SimpleGraph V} {σ : Index G → GraphAut G}

/-- **Fixed-factor case of Theorem 6.1**: the operation is `Q(T,a)^k`. -/
theorem class_form (hσ : IsPrimitiveSystem G σ) (hedge : G.edgeSet.Nonempty) (o : V)
    (𝒮 : Finset (Subgroup (Equiv.Perm V)))
    (hfac : ∀ A ∈ 𝒮, IsMinNormal A (displacementGroup (vertexLabel σ)) ∧ IsSimpleGroup A ∧
      ∃ a ∈ A, ∃ b ∈ A, a * b ≠ b * a)
    (hcommAB : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ≠ B → ∀ a ∈ A, ∀ b ∈ B, a * b = b * a)
    (hind : iSupIndep (fun A : 𝒮 => (A : Subgroup (Equiv.Perm V))))
    (hsup : (⨆ A ∈ 𝒮, A) = displacementGroup (vertexLabel σ))
    (hinv : ∀ h ∈ witnessGroup G IndexKind.full σ, ∀ A ∈ 𝒮, conjSub h A ∈ 𝒮)
    (htrans : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, ∃ h ∈ witnessGroup G IndexKind.full σ, conjSub h A = B)
    (hfix : ∀ A ∈ 𝒮, conjSub (vertexLabel σ o) A = A)
    (A0 : Subgroup (Equiv.Perm V)) (hA0 : A0 ∈ 𝒮) :
    IsClassForm (vertexOp σ) A0 (rootAut (vertexLabel σ o) (label_sq hσ.1 o) (hfix A0 hA0))
      𝒮.card := by
  classical
  set N := displacementGroup (vertexLabel σ) with hNdef
  set s := vertexLabel σ o with hsdef
  have hs2 : s * s = 1 := label_sq hσ.1 o
  have htr := transitive_of_normal hσ displacement_le_W (displacement_ne_bot hσ.1 hedge)
    (displacement_normal hσ.1)
  -- the factors as an indexed family
  let ι := {A // A ∈ 𝒮}
  let F : ι → Subgroup (Equiv.Perm V) := fun i => i.1
  have hc' : Pairwise fun i j : ι => ∀ x y, x ∈ F i → y ∈ F j → Commute x y :=
    fun i j hij x y hx hy => hcommAB i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h)) x hx y hy
  have hind' : iSupIndep F := hind
  have hsupF : (⨆ i, F i) = N := by
    rw [← hsup]
    apply le_antisymm
    · exact iSup_le fun i => le_iSup₂_of_le i.1 i.2 le_rfl
    · exact iSup₂_le fun A hA => le_iSup_of_le (⟨A, hA⟩ : ι) le_rfl
  have hmemN : ∀ {n}, n ∈ N → n ∈ ⨆ i, F i := fun hn => hsupF ▸ hn
  -- identifications of the factors with `A0`
  choose h hhW hho hhA using fun i : ι =>
    Wo_trans 𝒮 hσ hedge o (fun A hA => (hfac A hA).1) hinv htrans A0 hA0 i.1 i.2
  have hcs : ∀ i, h i * s = s * h i := fun i => (fix_iff_comm hσ hedge o (hhW i)).mp (hho i)
  let φ : ∀ i, A0 ≃* F i := fun i =>
    { toFun := fun t => ⟨h i * t * (h i)⁻¹, by
        show _ ∈ i.1
        rw [← hhA i, mem_conjSub]; convert t.property using 1; group⟩
      invFun := fun u => ⟨(h i)⁻¹ * u * h i, by
        have hu : (u : Equiv.Perm V) ∈ i.1 := u.property
        rw [← hhA i, mem_conjSub] at hu; exact hu⟩
      left_inv := fun t => Subtype.ext (by show (h i)⁻¹ * (h i * t * (h i)⁻¹) * h i = t; group)
      right_inv := fun u => Subtype.ext (by show h i * ((h i)⁻¹ * u * h i) * (h i)⁻¹ = u; group)
      map_mul' := fun x y => Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
  have hφ : ∀ i (t : A0), ((φ i t : F i) : Equiv.Perm V) = h i * t * (h i)⁻¹ := fun _ _ => rfl
  have hsF : ∀ i, conjSub s (F i) = F i := fun i => hfix i.1 i.2
  set a := rootAut s hs2 (hfix A0 hA0) with hadef
  have compat : ∀ i (t : A0), Coords.conjOn s (hsF i) (φ i t) = φ i (a t) := by
    intro i t
    apply Subtype.ext
    show s * (h i * t * (h i)⁻¹) * s⁻¹ = h i * (s * t * s⁻¹) * (h i)⁻¹
    calc s * (h i * t * (h i)⁻¹) * s⁻¹ = (s * h i) * t * (s * h i)⁻¹ := by group
      _ = (h i * s) * t * (h i * s)⁻¹ := by rw [← hcs i]
      _ = h i * (s * t * s⁻¹) * (h i)⁻¹ := by group
  -- coordinates in `A0`
  let crd : Equiv.Perm V → ∀ i, F i := Coords.coords F hc'
  have cmul : ∀ {n m}, n ∈ ⨆ i, F i → m ∈ ⨆ i, F i → crd (n * m) = crd n * crd m :=
    fun hn hm => Coords.coords_mul F hc' hind' hn hm
  have cinv : ∀ {n}, n ∈ ⨆ i, F i → crd n⁻¹ = (crd n)⁻¹ :=
    fun hn => Coords.coords_inv F hc' hind' hn
  have cconj : ∀ {n}, n ∈ ⨆ i, F i →
      ∀ i, crd (s * n * s⁻¹) i = Coords.conjOn s (hsF i) (crd n i) :=
    fun hn => Coords.coords_conj F hc' hind' s hsF hn
  have cΦ : ∀ {n}, n ∈ ⨆ i, F i → Coords.Φ F hc' (crd n) = n :=
    fun hn => Coords.Φ_coords F hc' hn
  have cΦ' : ∀ f, crd (Coords.Φ F hc' f) = f := Coords.coords_Φ F hc' hind'
  let c : Equiv.Perm V → ι → A0 := fun n i => (φ i).symm (crd n i)
  have hcrd_inv_mul : ∀ {n m}, n ∈ N → m ∈ N →
      crd (n⁻¹ * m) = (crd n)⁻¹ * crd m := by
    intro n m hn hm
    rw [cmul (Subgroup.inv_mem _ (hmemN hn)) (hmemN hm), cinv (hmemN hn)]
  have hφc : ∀ n i, φ i (c n i) = crd n i := fun n i => (φ i).apply_symm_apply _
  -- the coset criterion
  have cos_eq : ∀ {n m}, n ∈ N → m ∈ N →
      (n o = m o ↔ ∀ i, ((c n i : A0) : A0 ⧸ fixedSubgroup a) = c m i) := by
    intro n m hn hm
    have hnm : n⁻¹ * m ∈ ⨆ i, F i := hmemN (Subgroup.mul_mem _ (Subgroup.inv_mem _ hn) hm)
    rw [orbit_eq_iff hσ hedge o hn hm]
    have hcoord : ∀ i, crd (n⁻¹ * m) i = φ i ((c n i)⁻¹ * c m i) := by
      intro i
      rw [hcrd_inv_mul hn hm, map_mul, map_inv, hφc, hφc]
      rfl
    have hconj : ∀ i, crd (s * (n⁻¹ * m) * s⁻¹) i = φ i (a ((c n i)⁻¹ * c m i)) := by
      intro i
      rw [cconj hnm i, hcoord, compat]
    constructor
    · intro hθ i
      rw [QuotientGroup.eq]
      show a ((c n i)⁻¹ * c m i) = (c n i)⁻¹ * c m i
      have := congrArg (fun z => crd z i) hθ
      rw [hconj, hcoord] at this
      exact (φ i).injective this
    · intro hall
      have hfixed : ∀ i, a ((c n i)⁻¹ * c m i) = (c n i)⁻¹ * c m i := fun i =>
        QuotientGroup.eq.mp (hall i)
      have hsm : s * (n⁻¹ * m) * s⁻¹ ∈ ⨆ i, F i :=
        hmemN (conj_root_mem hσ.1 o (Subgroup.mul_mem _ (Subgroup.inv_mem _ hn) hm))
      have hcr : crd (s * (n⁻¹ * m) * s⁻¹) = crd (n⁻¹ * m) := by
        funext i
        rw [hconj, hfixed, ← hcoord]
      calc s * (n⁻¹ * m) * s⁻¹ = Coords.Φ F hc' (crd (s * (n⁻¹ * m) * s⁻¹)) := (cΦ hsm).symm
        _ = Coords.Φ F hc' (crd (n⁻¹ * m)) := by rw [hcr]
        _ = n⁻¹ * m := cΦ hnm
  -- the bijection
  have hcard : Fintype.card ι = 𝒮.card := Fintype.card_coe 𝒮
  let eqv : Fin 𝒮.card ≃ ι := (Fintype.equivFinOfCardEq hcard).symm
  choose nx hnxN hnxo using fun x => htr o x
  let e0 : V → (Fin 𝒮.card → A0 ⧸ fixedSubgroup a) :=
    fun x j => ((c (nx x) (eqv j) : A0) : A0 ⧸ fixedSubgroup a)
  have he0 : ∀ {n}, n ∈ N → e0 (n o) = fun j => ((c n (eqv j) : A0) : A0 ⧸ fixedSubgroup a) := by
    intro n hn
    funext j
    exact (cos_eq (hnxN (n o)) hn).mp (hnxo (n o)) (eqv j)
  have hinj : Function.Injective e0 := by
    intro x y hxy
    rw [← hnxo x, ← hnxo y]
    apply (cos_eq (hnxN x) (hnxN y)).mpr
    intro i
    have := congrFun hxy (eqv.symm i)
    simp only [e0, Equiv.apply_symm_apply] at this
    exact this
  have hsurj : Function.Surjective e0 := by
    intro q
    let t : Fin 𝒮.card → A0 := fun j => (q j).out
    let f : ∀ i, F i := fun i => φ i (t (eqv.symm i))
    have hfN : Coords.Φ F hc' f ∈ N := hsupF ▸ Coords.Φ_mem F hc' f
    refine ⟨Coords.Φ F hc' f o, ?_⟩
    rw [he0 hfN]
    funext j
    have : c (Coords.Φ F hc' f) (eqv j) = t j := by
      show (φ (eqv j)).symm (crd (Coords.Φ F hc' f) (eqv j)) = t j
      rw [cΦ']
      show (φ (eqv j)).symm (φ (eqv j) (t (eqv.symm (eqv j)))) = t j
      rw [MulEquiv.symm_apply_apply, Equiv.symm_apply_apply]
    rw [this]
    exact QuotientGroup.out_eq' (q j)
  let e : V ≃ (Fin 𝒮.card → A0 ⧸ fixedSubgroup a) := Equiv.ofBijective e0 ⟨hinj, hsurj⟩
  -- the factor group
  obtain ⟨hA0min, hA0simple, ⟨x₁, hx₁, x₂, hx₂, hx12⟩⟩ := hfac A0 hA0
  have hT : IsNonabelianFiniteSimple A0 :=
    ⟨inferInstance, hA0simple, ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, fun h => hx12 (congrArg Subtype.val h)⟩⟩
  -- `a ≠ 1`
  have ha1 : a ≠ 1 := by
    intro h1
    apply hA0min.2.1
    rw [eq_bot_iff]
    intro t ht
    rw [Subgroup.mem_bot]
    have hcomm : ∀ z ∈ A0, z * s = s * z := by
      intro z hz
      have : a ⟨z, hz⟩ = ⟨z, hz⟩ := by rw [h1]; rfl
      have hz' : s * z * s⁻¹ = z := congrArg Subtype.val this
      calc z * s = s * z * s⁻¹ * s := by rw [hz']
        _ = s * z := by group
    apply Equiv.ext
    intro x
    obtain ⟨m, hm, rfl⟩ := htr o x
    have hz : m⁻¹ * t * m ∈ A0 := by
      have := hA0min.2.2.1 m⁻¹ (Subgroup.inv_mem _ hm) t ht
      simpa using this
    have hzN : m⁻¹ * t * m ∈ N := hA0min.1 hz
    have hfo : (m⁻¹ * t * m) o = o := by
      have := (orbit_eq_iff hσ hedge o N.one_mem hzN).mpr (by
        simp only [inv_one, one_mul]
        rw [(conj_eq_iff s _).mpr (hcomm _ hz)])
      exact this.symm
    show t (m o) = m o
    have : (m * (m⁻¹ * t * m)) o = m o := by
      rw [Equiv.Perm.mul_apply, hfo]
    rw [show m * (m⁻¹ * t * m) = t * m by group] at this
    exact this
  refine ⟨hT, ha1, rootAut_sq s hs2 _, Finset.card_pos.mpr ⟨A0, hA0⟩, e, ?_⟩
  -- the operation formula
  intro x y t u hx hy i
  set n := nx x
  set m := nx y
  have hn := hnxN x
  have hm := hnxN y
  have hxo : n o = x := hnxo x
  have hyo : m o = y := hnxo y
  have hop := op_coset hσ.1 o (m := m) (displacement_le_W hn)
  rw [hxo, hyo] at hop
  set w := n * (s * (n⁻¹ * m) * s⁻¹)
  have hwN : w ∈ N := Subgroup.mul_mem _ hn (conj_root_mem hσ.1 o
    (Subgroup.mul_mem _ (Subgroup.inv_mem _ hn) hm))
  have hcw : ∀ j, c w j = c n j * a ((c n j)⁻¹ * c m j) := by
    intro j
    apply (φ j).injective
    rw [hφc, map_mul, hφc, ← compat]
    rw [show crd w = crd n * crd (s * (n⁻¹ * m) * s⁻¹) from
      cmul (hmemN hn) (hmemN (conj_root_mem hσ.1 o
        (Subgroup.mul_mem _ (Subgroup.inv_mem _ hn) hm)))]
    rw [Pi.mul_apply, cconj (hmemN (Subgroup.mul_mem _ (Subgroup.inv_mem _ hn) hm)) j]
    congr 2
    rw [hcrd_inv_mul hn hm, map_mul, map_inv, hφc, hφc]
    rfl
  show e0 (vertexOp σ x y) i = _
  rw [hop, he0 hwN]
  simp only [hcw]
  have hxi : e0 x i = ((c n (eqv i) : A0) : A0 ⧸ fixedSubgroup a) := by
    rw [← hxo, he0 hn]
  have hyi : e0 y i = ((c m (eqv i) : A0) : A0 ⧸ fixedSubgroup a) := by
    rw [← hyo, he0 hm]
  exact classOp_wd a ((hxi.symm.trans (hx i))) ((hyi.symm.trans (hy i)))

end Main

end RSGPaper.CoarseClass


-- ===== Work_CoarseClassPair =====

open RSGRecognition

set_option autoImplicit false

namespace RSGPaper.CoarseClassPair

open RSGPaper RSGPaper.PrimH RSGPaper.CoarseNA RSGPaper.CoarseClass MinNormal MinNormal.Coords

/-- In a nonabelian finite simple group, `conj w` commutes with `a` only if `a w = w`. -/
lemma fixed_of_conj_comm {T : Type} [Group T] (hT : IsNonabelianFiniteSimple T) (a : MulAut T)
    {w : T} (h : MulAut.conj w * a * (MulAut.conj w)⁻¹ = a) : a w = w := by
  obtain ⟨-, hsimple, x, y, hxy⟩ := hT
  -- `w a(w)⁻¹` is central
  have hcen : ∀ z : T, (w * (a w)⁻¹) * z = z * (w * (a w)⁻¹) := by
    intro z
    obtain ⟨v, rfl⟩ : ∃ v, a v = z := ⟨a.symm z, a.apply_symm_apply z⟩
    have hz := congrArg (fun φ : MulAut T => φ v) h
    rw [MulAut.mul_apply, MulAut.mul_apply, MulAut.conj_inv_apply, MulAut.conj_apply,
      map_mul, map_mul, map_inv] at hz
    calc w * (a w)⁻¹ * a v = (w * ((a w)⁻¹ * a v * a w) * w⁻¹) * (w * (a w)⁻¹) := by group
      _ = a v * (w * (a w)⁻¹) := by rw [hz]
  have hc : Subgroup.center T = ⊥ := by
    rcases hsimple.eq_bot_or_eq_top_of_normal (Subgroup.center T) inferInstance with h | h
    · exact h
    · exfalso
      apply hxy
      have : y ∈ Subgroup.center T := by rw [h]; trivial
      exact Subgroup.mem_center_iff.mp this x
  have hmem : w * (a w)⁻¹ ∈ Subgroup.center T :=
    Subgroup.mem_center_iff.mpr fun z => (hcen z).symm
  rw [hc, Subgroup.mem_bot] at hmem
  calc a w = (w * (a w)⁻¹)⁻¹ * w := by group
    _ = w := by rw [hmem, inv_one, one_mul]

section Main

variable {V : Type} [Finite V] {G : SimpleGraph V} {σ : Index G → GraphAut G}

/-- **Fixed-factor case, `k ≥ 2`**: some two conjugates of `a` have trivial common stabilizer. -/
theorem class_pair_stab (hσ : IsPrimitiveSystem G σ) (hedge : G.edgeSet.Nonempty) (o : V)
    (𝒮 : Finset (Subgroup (Equiv.Perm V)))
    (hfac : ∀ A ∈ 𝒮, IsMinNormal A (displacementGroup (vertexLabel σ)) ∧ IsSimpleGroup A ∧
      ∃ a ∈ A, ∃ b ∈ A, a * b ≠ b * a)
    (hcommAB : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ≠ B → ∀ a ∈ A, ∀ b ∈ B, a * b = b * a)
    (hind : iSupIndep (fun A : 𝒮 => (A : Subgroup (Equiv.Perm V))))
    (hsup : (⨆ A ∈ 𝒮, A) = displacementGroup (vertexLabel σ))
    (hinv : ∀ h ∈ witnessGroup G IndexKind.full σ, ∀ A ∈ 𝒮, conjSub h A ∈ 𝒮)
    (htrans : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, ∃ h ∈ witnessGroup G IndexKind.full σ, conjSub h A = B)
    (hfix : ∀ A ∈ 𝒮, conjSub (vertexLabel σ o) A = A)
    (A0 : Subgroup (Equiv.Perm V)) (hA0 : A0 ∈ 𝒮) (hk : 2 ≤ 𝒮.card) :
    HasTrivialPairStabilizer A0 (rootAut (vertexLabel σ o) (label_sq hσ.1 o) (hfix A0 hA0)) := by
  classical
  set N := displacementGroup (vertexLabel σ) with hNdef
  set W := witnessGroup G IndexKind.full σ with hWdef
  set s := vertexLabel σ o with hsdef
  have hs2 : s * s = 1 := label_sq hσ.1 o
  have htr := transitive_of_normal hσ displacement_le_W (displacement_ne_bot hσ.1 hedge)
    (displacement_normal hσ.1)
  -- vertex labels fix every factor
  have hlabfix : ∀ x, ∀ A ∈ 𝒮, conjSub (vertexLabel σ x) A = A := by
    intro x A hA
    obtain ⟨n, hn, rfl⟩ := htr o x
    rw [label_conj hσ.1 (displacement_le_W hn) o, ← conjSub_conjSub, ← conjSub_conjSub,
      conjSub_eq_of_normalized (hfac A hA).1.2.2.1 (Subgroup.inv_mem _ hn), hfix A hA,
      conjSub_eq_of_normalized (hfac A hA).1.2.2.1 hn]
  -- some edge witness moves a factor
  have hmove : ∃ (e : G.edgeSet) (A : Subgroup (Equiv.Perm V)), A ∈ 𝒮 ∧
      conjSub (σ (.inr e)).val A ≠ A := by
    by_contra hno
    push Not at hno
    let St : Subgroup (Equiv.Perm V) :=
      { carrier := {w | ∀ A ∈ 𝒮, conjSub w A = A}
        mul_mem' := fun {w w'} hw hw' A hA => by
          show conjSub (w * w') A = A
          rw [← conjSub_conjSub, hw' A hA, hw A hA]
        one_mem' := fun A _ => conjSub_one A
        inv_mem' := fun {w} hw A hA => by
          show conjSub w⁻¹ A = A
          conv_lhs => rw [← hw A hA]
          rw [conjSub_conjSub, inv_mul_cancel, conjSub_one] }
    have hWSt : W ≤ St := by
      rw [hWdef, witnessGroup, Subgroup.closure_le]
      rintro _ ⟨(x | e), rfl⟩
      · exact hlabfix x
      · exact hno e
    obtain ⟨A, hA, B, hB, hAB⟩ := Finset.one_lt_card.mp hk
    obtain ⟨w, hw, hwAB⟩ := htrans A hA B hB
    rw [hWSt hw A hA] at hwAB
    exact hAB hwAB
  obtain ⟨e, A, hA, hmv⟩ := hmove
  obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep e.val
  set r := (σ (.inr e)).val with hrdef
  have hrW : r ∈ W := Subgroup.subset_closure ⟨.inr e, rfl⟩
  have hsupp := (thm_3_2_supporting_subgroup_criterion G IndexKind.full).2.1 σ hσ.1
  -- elements of `A` fixing both endpoints are trivial
  have hkill : ∀ t ∈ A, t u = u → t v = v → t = 1 := by
    intro t ht htu htv
    have htW : t ∈ W := displacement_le_W ((hfac A hA).1.1 ht)
    let t' : GraphAut G := ⟨t, witness_le_aut σ htW⟩
    have hS := hsupp.2 t' htW (.inr e)
    have he : edgeImage G t' e = e := by
      apply Subtype.ext
      change Sym2.map t e.val = e.val
      rw [← huv]
      change Sym2.map t s(u, v) = s(u, v)
      rw [Sym2.map_mk, htu, htv]
    change σ (.inr (edgeImage G t' e)) = t' * σ (.inr e) * t'⁻¹ at hS
    rw [he] at hS
    have hrt : r = t * r * t⁻¹ := congrArg Subtype.val hS
    have hB := hinv r hrW A hA
    have htB : t ∈ conjSub r A := by
      rw [mem_conjSub]
      have : r⁻¹ * t * r = t := by
        calc r⁻¹ * t * r = r⁻¹ * (t * r * t⁻¹) * t := by group
          _ = t := by rw [← hrt]; group
      rw [this]; exact ht
    have hd := inf_eq_bot_of_ne (hfac A hA).1 (hfac _ hB).1 (Ne.symm hmv)
    have : t ∈ A ⊓ conjSub r A := ⟨ht, htB⟩
    rw [hd, Subgroup.mem_bot] at this
    exact this
  -- coordinates
  let ι := {A // A ∈ 𝒮}
  let F : ι → Subgroup (Equiv.Perm V) := fun i => i.1
  have hc' : Pairwise fun i j : ι => ∀ x y, x ∈ F i → y ∈ F j → Commute x y :=
    fun i j hij x y hx hy => hcommAB i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h)) x hx y hy
  have hind' : iSupIndep F := hind
  have hsupF : (⨆ i, F i) = N := by
    rw [← hsup]
    apply le_antisymm
    · exact iSup_le fun i => le_iSup₂_of_le i.1 i.2 le_rfl
    · exact iSup₂_le fun A hA => le_iSup_of_le (⟨A, hA⟩ : ι) le_rfl
  have hmemN : ∀ {n}, n ∈ N → n ∈ ⨆ i, F i := fun hn => hsupF ▸ hn
  let i : ι := ⟨A, hA⟩
  -- identification of `A0` with `A`
  obtain ⟨h, hhW, hho, hhA⟩ :=
    Wo_trans 𝒮 hσ hedge o (fun A hA => (hfac A hA).1) hinv htrans A0 hA0 A hA
  have hcs : h * s = s * h := (fix_iff_comm hσ hedge o hhW).mp hho
  have hφmem : ∀ t : A0, h * t * h⁻¹ ∈ A := by
    intro t; rw [← hhA, mem_conjSub]; convert t.property using 1; group
  let φ : A0 →* Equiv.Perm V :=
    { toFun := fun t => h * t * h⁻¹
      map_one' := by simp
      map_mul' := fun x y => by simp only [Subgroup.coe_mul]; group }
  have hφinj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    have : h * x * h⁻¹ = h * y * h⁻¹ := hxy
    calc (x : Equiv.Perm V) = h⁻¹ * (h * x * h⁻¹) * h := by group
      _ = h⁻¹ * (h * y * h⁻¹) * h := by rw [this]
      _ = y := by group
  have hφsurj : ∀ z ∈ A, ∃ t : A0, φ t = z := by
    intro z hz
    rw [← hhA, mem_conjSub] at hz
    exact ⟨⟨_, hz⟩, by show h * (h⁻¹ * z * h) * h⁻¹ = z; group⟩
  set a := rootAut s hs2 (hfix A0 hA0)
  have compat : ∀ t : A0, s * φ t * s⁻¹ = φ (a t) := by
    intro t
    show s * (h * t * h⁻¹) * s⁻¹ = h * (s * t * s⁻¹) * h⁻¹
    calc s * (h * t * h⁻¹) * s⁻¹ = (s * h) * t * (s * h)⁻¹ := by group
      _ = (h * s) * t * (h * s)⁻¹ := by rw [← hcs]
      _ = h * (s * t * s⁻¹) * h⁻¹ := by group
  -- the endpoints
  obtain ⟨n, hn, hno⟩ := htr o u
  obtain ⟨m, hm, hmo⟩ := htr o v
  obtain ⟨t1, ht1⟩ := hφsurj _ (Coords.coords F hc' n i).property
  obtain ⟨t2, ht2⟩ := hφsurj _ (Coords.coords F hc' m i).property
  obtain ⟨hA0min, hA0simple, ⟨x₁, hx₁, x₂, hx₂, hx12⟩⟩ := hfac A0 hA0
  have hT : IsNonabelianFiniteSimple A0 :=
    ⟨inferInstance, hA0simple, ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, fun h => hx12 (congrArg Subtype.val h)⟩⟩
  -- fixing an endpoint
  have fixes : ∀ {p : Equiv.Perm V} (hp : p ∈ N) {t₀ : A0},
      φ t₀ = (Coords.coords F hc' p i : Equiv.Perm V) → ∀ t : A0,
      a (t₀⁻¹ * t * t₀) = t₀⁻¹ * t * t₀ → φ t (p o) = p o := by
    intro p hp t₀ ht₀ t hfx
    have hz : φ t ∈ A := hφmem t
    have hconj := Coords.conj_eq_coord F hc' hind' (hmemN (Subgroup.inv_mem _ hp)) (i := i) hz
    rw [Coords.coords_inv F hc' hind' (hmemN hp)] at hconj
    simp only [Pi.inv_apply, inv_inv, Subgroup.coe_inv] at hconj
    rw [← ht₀] at hconj
    have hw : p⁻¹ * φ t * p = φ (t₀⁻¹ * t * t₀) := by
      rw [hconj, map_mul, map_mul, map_inv]
    have hwW : φ (t₀⁻¹ * t * t₀) ∈ W := displacement_le_W ((hfac A hA).1.1 (hφmem _))
    have hcomm : φ (t₀⁻¹ * t * t₀) * s = s * φ (t₀⁻¹ * t * t₀) := by
      have := compat (t₀⁻¹ * t * t₀)
      rw [hfx] at this
      calc φ (t₀⁻¹ * t * t₀) * s = s * φ (t₀⁻¹ * t * t₀) * s⁻¹ * s := by rw [this]
        _ = s * φ (t₀⁻¹ * t * t₀) := by group
    have hfo := (fix_iff_comm hσ hedge o hwW).mpr hcomm
    rw [← hw] at hfo
    have : (p * (p⁻¹ * φ t * p)) o = p o := by rw [Equiv.Perm.mul_apply, hfo]
    rw [show p * (p⁻¹ * φ t * p) = φ t * p by group] at this
    exact this
  refine ⟨t1, t2, ?_⟩
  intro b c t hb hc
  have hb' : MulAut.conj t * (MulAut.conj t1 * a * (MulAut.conj t1)⁻¹) * (MulAut.conj t)⁻¹ =
      MulAut.conj t1 * a * (MulAut.conj t1)⁻¹ := hb
  have hc'' : MulAut.conj t * (MulAut.conj t2 * a * (MulAut.conj t2)⁻¹) * (MulAut.conj t)⁻¹ =
      MulAut.conj t2 * a * (MulAut.conj t2)⁻¹ := hc
  have hfixw : ∀ t₀ : A0, MulAut.conj t * (MulAut.conj t₀ * a * (MulAut.conj t₀)⁻¹) *
      (MulAut.conj t)⁻¹ = MulAut.conj t₀ * a * (MulAut.conj t₀)⁻¹ →
      a (t₀⁻¹ * t * t₀) = t₀⁻¹ * t * t₀ := by
    intro t₀ h0
    apply fixed_of_conj_comm hT a
    have : MulAut.conj (t₀⁻¹ * t * t₀) =
        (MulAut.conj t₀)⁻¹ * MulAut.conj t * MulAut.conj t₀ := by
      simp only [map_mul, map_inv]
    rw [this]
    calc (MulAut.conj t₀)⁻¹ * MulAut.conj t * MulAut.conj t₀ * a *
          ((MulAut.conj t₀)⁻¹ * MulAut.conj t * MulAut.conj t₀)⁻¹
        = (MulAut.conj t₀)⁻¹ * (MulAut.conj t * (MulAut.conj t₀ * a * (MulAut.conj t₀)⁻¹) *
          (MulAut.conj t)⁻¹) * MulAut.conj t₀ := by group
      _ = (MulAut.conj t₀)⁻¹ * (MulAut.conj t₀ * a * (MulAut.conj t₀)⁻¹) * MulAut.conj t₀ := by
          rw [h0]
      _ = a := by group
  have hu := fixes hn ht1 t (hfixw t1 hb')
  have hv := fixes hm ht2 t (hfixw t2 hc'')
  rw [hno] at hu
  rw [hmo] at hv
  have := hkill (φ t) (hφmem t) hu hv
  exact hφinj (this.trans (map_one φ).symm)

end Main

end RSGPaper.CoarseClassPair


-- ===== Work_CoarseCore =====

open RSGRecognition

set_option autoImplicit false

namespace RSGPaper.CoarseCore

open RSGPaper RSGPaper.PrimH RSGPaper.CoarseNA RSGPaper.CoarseClass MinNormal MinNormal.Coords

section Main

variable {V : Type} [Finite V] {G : SimpleGraph V} {σ : Index G → GraphAut G}

/-- **Paired case**: every witness maps each pair `{A, s A}` into itself, so there is a single
pair. -/
theorem single_pair (hσ : IsPrimitiveSystem G σ) (hedge : G.edgeSet.Nonempty) (o : V)
    (𝒮 : Finset (Subgroup (Equiv.Perm V)))
    (hfac : ∀ A ∈ 𝒮, IsMinNormal A (displacementGroup (vertexLabel σ)) ∧ IsSimpleGroup A ∧
      ∃ a ∈ A, ∃ b ∈ A, a * b ≠ b * a)
    (hcommAB : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ≠ B → ∀ a ∈ A, ∀ b ∈ B, a * b = b * a)
    (hind : iSupIndep (fun A : 𝒮 => (A : Subgroup (Equiv.Perm V))))
    (hsup : (⨆ A ∈ 𝒮, A) = displacementGroup (vertexLabel σ))
    (hinv : ∀ h ∈ witnessGroup G IndexKind.full σ, ∀ A ∈ 𝒮, conjSub h A ∈ 𝒮)
    (htrans : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, ∃ h ∈ witnessGroup G IndexKind.full σ, conjSub h A = B)
    (hnofix : ∀ A ∈ 𝒮, conjSub (vertexLabel σ o) A ≠ A) :
    ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, B = A ∨ B = conjSub (vertexLabel σ o) A := by
  classical
  set N := displacementGroup (vertexLabel σ) with hNdef
  set W := witnessGroup G IndexKind.full σ with hWdef
  set s := vertexLabel σ o with hsdef
  have hs2 : s * s = 1 := label_sq hσ.1 o
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
  have hss : ∀ X, conjSub s (conjSub s X) = X := fun X => by
    rw [conjSub_conjSub, hs2, conjSub_one]
  have hsW : s ∈ W := label_mem o
  have htr := transitive_of_normal hσ displacement_le_W (displacement_ne_bot hσ.1 hedge)
    (displacement_normal hσ.1)
  -- vertex labels act on factors as `s`
  have hlab : ∀ x, ∀ X ∈ 𝒮, conjSub (vertexLabel σ x) X = conjSub s X := by
    intro x X hX
    obtain ⟨n, hn, rfl⟩ := htr o x
    rw [label_conj hσ.1 (displacement_le_W hn) o, ← conjSub_conjSub, ← conjSub_conjSub,
      conjSub_eq_of_normalized (hfac X hX).1.2.2.1 (Subgroup.inv_mem _ hn),
      conjSub_eq_of_normalized (hfac _ (hinv s hsW X hX)).1.2.2.1 hn]
  -- coordinates
  let ι := {A // A ∈ 𝒮}
  let F : ι → Subgroup (Equiv.Perm V) := fun i => i.1
  have hc' : Pairwise fun i j : ι => ∀ x y, x ∈ F i → y ∈ F j → Commute x y :=
    fun i j hij x y hx hy => hcommAB i.1 i.2 j.1 j.2 (fun h => hij (Subtype.ext h)) x hx y hy
  have hind' : iSupIndep F := hind
  have hsupF : (⨆ i, F i) = N := by
    rw [← hsup]
    apply le_antisymm
    · exact iSup_le fun i => le_iSup₂_of_le i.1 i.2 le_rfl
    · exact iSup₂_le fun A hA => le_iSup_of_le (⟨A, hA⟩ : ι) le_rfl
  have hmemN : ∀ {n}, n ∈ N → n ∈ ⨆ i, F i := fun hn => hsupF ▸ hn
  have hFN : ∀ {X}, X ∈ 𝒮 → ∀ {z}, z ∈ X → z ∈ ⨆ i, F i := fun hX _ hz =>
    Subgroup.mem_iSup_of_mem (⟨_, hX⟩ : ι) hz
  have hsupp := (thm_3_2_supporting_subgroup_criterion G IndexKind.full).2.1 σ hσ.1
  -- Step 1: each edge witness maps `A` into `{A, s A}`
  have hedgepair : ∀ (e : G.edgeSet), ∀ A ∈ 𝒮,
      conjSub (σ (.inr e)).val A = A ∨ conjSub (σ (.inr e)).val A = conjSub s A := by
    intro e A hA
    by_contra hcon
    push Not at hcon
    obtain ⟨hBA, hBsA⟩ := hcon
    set r := (σ (.inr e)).val with hrdef
    have hrW : r ∈ W := Subgroup.subset_closure ⟨.inr e, rfl⟩
    obtain ⟨⟨u, v⟩, huv⟩ := Quot.exists_rep e.val
    set sA := conjSub s A
    have hsA : sA ∈ 𝒮 := hinv s hsW A hA
    set B := conjSub r A
    have hB : B ∈ 𝒮 := hinv r hrW A hA
    -- `r (s A) = s B`
    have hrs : conjSub r sA = conjSub s B := by
      have hrsr : r * s * r⁻¹ = vertexLabel σ (r o) := (label_conj hσ.1 hrW o).symm
      calc conjSub r sA = conjSub (r * s * r⁻¹) (conjSub r A) := by
            rw [conjSub_conjSub, conjSub_conjSub]; congr 1; group
        _ = conjSub s B := by rw [hrsr, hlab (r o) B hB]
    have hsB : conjSub s B ∈ 𝒮 := hinv s hsW B hB
    have hsBA : conjSub s B ≠ A := by
      intro h; apply hBsA
      have := congrArg (conjSub s) h
      rwa [hss] at this
    have hsBsA : conjSub s B ≠ sA := by
      intro h; apply hBA
      have := congrArg (conjSub s) h
      rwa [hss, hss] at this
    have hAsA : A ≠ sA := (hnofix A hA).symm
    have hconjA : ∀ {z}, z ∈ A → s * z * s⁻¹ ∈ sA := fun hz => by
      rw [mem_conjSub]; convert hz using 1; group
    have hconjsA : ∀ {z}, z ∈ sA → s⁻¹ * z * s ∈ A := fun hz => (mem_conjSub).mp hz
    -- endpoints
    obtain ⟨n, hn, hno⟩ := htr o u
    obtain ⟨m, hm, hmo⟩ := htr o v
    let iA : ι := ⟨A, hA⟩
    let isA : ι := ⟨sA, hsA⟩
    let crd : Equiv.Perm V → ∀ i, F i := Coords.coords F hc'
    let q : Equiv.Perm V → Equiv.Perm V := fun p =>
      (crd p isA : Equiv.Perm V) * s * (crd p iA : Equiv.Perm V)⁻¹
    have hqA : ∀ p, ∀ {z}, z ∈ A → q p * z * (q p)⁻¹ ∈ sA := by
      intro p z hz
      have h1 : (crd p iA : Equiv.Perm V)⁻¹ * z * (crd p iA : Equiv.Perm V) ∈ A :=
        A.mul_mem (A.mul_mem (A.inv_mem (crd p iA).property) hz) (crd p iA).property
      have h2 := hconjA h1
      have h3 : (crd p isA : Equiv.Perm V) * (s * ((crd p iA : Equiv.Perm V)⁻¹ * z *
          (crd p iA : Equiv.Perm V)) * s⁻¹) * (crd p isA : Equiv.Perm V)⁻¹ ∈ sA :=
        sA.mul_mem (sA.mul_mem (crd p isA).property h2) (sA.inv_mem (crd p isA).property)
      convert h3 using 1
      simp only [q]; group
    -- the element `z0 = q_m⁻¹ q_n` lies in `A`
    have hz0 : (q m)⁻¹ * q n ∈ A := by
      have hx : (crd m isA : Equiv.Perm V)⁻¹ * (crd n isA : Equiv.Perm V) ∈ sA :=
        sA.mul_mem (sA.inv_mem (crd m isA).property) (crd n isA).property
      have := A.mul_mem (A.mul_mem (crd m iA).property (hconjsA hx))
        (A.inv_mem (crd n iA).property)
      convert this using 1
      simp only [q]; group
    -- a nontrivial `g1 ∈ A` commuting with `z0`
    obtain ⟨g1, hg1A, hg11, hg1c⟩ : ∃ g1 ∈ A, g1 ≠ 1 ∧
        g1 * ((q m)⁻¹ * q n) = ((q m)⁻¹ * q n) * g1 := by
      by_cases hz : (q m)⁻¹ * q n = 1
      · obtain ⟨g, hg1⟩ := (Subgroup.ne_bot_iff_exists_ne_one).mp (hfac A hA).1.2.1
        refine ⟨g, g.property, fun h => hg1 (Subtype.ext h), ?_⟩
        rw [hz, mul_one, one_mul]
      · exact ⟨_, hz0, hz, rfl⟩
    set g2 := q n * g1 * (q n)⁻¹
    have hg2 : g2 ∈ sA := hqA n hg1A
    have hg2m : g2 = q m * g1 * (q m)⁻¹ := by
      calc g2 = q m * (((q m)⁻¹ * q n) * g1 * ((q m)⁻¹ * q n)⁻¹) * (q m)⁻¹ := by
            simp only [g2]; group
        _ = q m * (g1 * ((q m)⁻¹ * q n) * ((q m)⁻¹ * q n)⁻¹) * (q m)⁻¹ := by rw [hg1c]
        _ = q m * g1 * (q m)⁻¹ := by group
    set g := g1 * g2
    have hgN : g ∈ N := N.mul_mem ((hfac A hA).1.1 hg1A) ((hfac sA hsA).1.1 hg2)
    -- `g` fixes both endpoints
    have hfixp : ∀ {p}, p ∈ N → g2 = q p * g1 * (q p)⁻¹ → g (p o) = p o := by
      intro p hp hg2p
      have hpi : (p⁻¹ : Equiv.Perm V) ∈ ⨆ i, F i := hmemN (N.inv_mem hp)
      have hc1 := Coords.conj_eq_coord F hc' hind' hpi (i := iA) hg1A
      have hc2 := Coords.conj_eq_coord F hc' hind' hpi (i := isA) hg2
      rw [Coords.coords_inv F hc' hind' (hmemN hp)] at hc1 hc2
      simp only [Pi.inv_apply, Subgroup.coe_inv, inv_inv] at hc1 hc2
      set x1 := (crd p iA : Equiv.Perm V)⁻¹ * g1 * (crd p iA : Equiv.Perm V)
      set x2 := (crd p isA : Equiv.Perm V)⁻¹ * g2 * (crd p isA : Equiv.Perm V)
      have hx1 : x1 ∈ A := A.mul_mem (A.mul_mem (A.inv_mem (crd p iA).property) hg1A)
        (crd p iA).property
      have hx2 : x2 = s * x1 * s⁻¹ := by
        simp only [x2, x1]; rw [hg2p]; simp only [q]; group
      have hx2A : x2 ∈ sA := by rw [hx2]; exact hconjA hx1
      have hpg : p⁻¹ * g * p = x1 * x2 := by
        calc p⁻¹ * g * p = (p⁻¹ * g1 * p) * (p⁻¹ * g2 * p) := by simp only [g]; group
          _ = x1 * x2 := by rw [hc1, hc2]
      have hcomm12 : x1 * x2 = x2 * x1 := hcommAB A hA sA hsA hAsA x1 hx1 x2 hx2A
      have hXs : (x1 * x2) * s = s * (x1 * x2) := by
        apply (conj_eq_iff s _).mp
        calc s * (x1 * x2) * s⁻¹ = (s * x1 * s⁻¹) * (s * x2 * s⁻¹) := by group
          _ = x2 * (s * (s * x1 * s⁻¹) * s⁻¹) := by rw [← hx2]
          _ = x2 * x1 := by rw [hsinv]; calc x2 * (s * (s * x1 * s) * s) =
                x2 * ((s * s) * x1 * (s * s)) := by group
              _ = x2 * x1 := by rw [hs2]; group
          _ = x1 * x2 := hcomm12.symm
      have hXW : x1 * x2 ∈ W :=
        hpg ▸ displacement_le_W (N.mul_mem (N.mul_mem (N.inv_mem hp) hgN) hp)
      have hfo := (fix_iff_comm hσ hedge o hXW).mpr hXs
      rw [← hpg] at hfo
      have : (p * (p⁻¹ * g * p)) o = p o := by rw [Equiv.Perm.mul_apply, hfo]
      rwa [show p * (p⁻¹ * g * p) = g * p by group] at this
    have hgu : g u = u := by rw [← hno]; exact hfixp hn rfl
    have hgv : g v = v := by rw [← hmo]; exact hfixp hm hg2m
    -- `r` centralizes `g`
    have hgW : g ∈ W := displacement_le_W hgN
    let g' : GraphAut G := ⟨g, witness_le_aut σ hgW⟩
    have hS := hsupp.2 g' hgW (.inr e)
    have he : edgeImage G g' e = e := by
      apply Subtype.ext
      change Sym2.map g e.val = e.val
      rw [← huv]
      change Sym2.map g s(u, v) = s(u, v)
      rw [Sym2.map_mk, hgu, hgv]
    change σ (.inr (edgeImage G g' e)) = g' * σ (.inr e) * g'⁻¹ at hS
    rw [he] at hS
    have hrg : r * g * r⁻¹ = g := by
      have hrt : r = g * r * g⁻¹ := congrArg Subtype.val hS
      calc r * g * r⁻¹ = (g * r * g⁻¹) * g * r⁻¹ := by rw [← hrt]
        _ = g := by group
    -- compare `A`-coordinates
    have hrg1 : r * g1 * r⁻¹ ∈ B := by rw [mem_conjSub]; convert hg1A using 1; group
    have hrg2 : r * g2 * r⁻¹ ∈ conjSub s B := by
      rw [← hrs, mem_conjSub]; convert hg2 using 1; group
    let iB : ι := ⟨B, hB⟩
    let isB : ι := ⟨conjSub s B, hsB⟩
    have hiBA : iB ≠ iA := fun h => hBA (congrArg Subtype.val h)
    have hisBA : isB ≠ iA := fun h => hsBA (congrArg Subtype.val h)
    have hisAA : isA ≠ iA := fun h => hAsA (congrArg Subtype.val h).symm
    have hcg : (crd g iA : Equiv.Perm V) = g1 := by
      simp only [crd, g]
      rw [Coords.coords_mul F hc' hind' (hFN hA hg1A) (hFN hsA hg2),
        Coords.coords_single F hc' hind' (i := iA) hg1A,
        Coords.coords_single F hc' hind' (i := isA) hg2, Pi.mul_apply, Pi.mulSingle_eq_same,
        Pi.mulSingle_eq_of_ne hisAA.symm, mul_one]
    have hcrg : (crd (r * g * r⁻¹) iA : Equiv.Perm V) = 1 := by
      have hsplit : r * g * r⁻¹ = (r * g1 * r⁻¹) * (r * g2 * r⁻¹) := by simp only [g]; group
      simp only [crd]
      rw [hsplit, Coords.coords_mul F hc' hind' (hFN hB hrg1) (hFN hsB hrg2),
        Coords.coords_single F hc' hind' (i := iB) hrg1,
        Coords.coords_single F hc' hind' (i := isB) hrg2, Pi.mul_apply,
        Pi.mulSingle_eq_of_ne hiBA.symm, Pi.mulSingle_eq_of_ne hisBA.symm, mul_one]
      rfl
    apply hg11
    rw [← hcg, ← hcrg, hrg]
  -- Step 2: the pair of each factor is invariant under `W`
  intro A hA B hB
  let St : Subgroup (Equiv.Perm V) :=
    { carrier := {w | ∀ X ∈ 𝒮, conjSub w X = X ∨ conjSub w X = conjSub s X}
      mul_mem' := fun {w w'} hw hw' X hX => by
        show conjSub (w * w') X = X ∨ conjSub (w * w') X = conjSub s X
        rw [← conjSub_conjSub]
        rcases hw' X hX with h | h
        · rw [h]; exact hw X hX
        · rw [h]
          rcases hw _ (hinv s hsW X hX) with h' | h'
          · exact Or.inr h'
          · left; rw [h', hss]
      one_mem' := fun X _ => Or.inl (conjSub_one X)
      inv_mem' := fun {w} hw X hX => by
        show conjSub w⁻¹ X = X ∨ conjSub w⁻¹ X = conjSub s X
        have hback : ∀ Y, conjSub w⁻¹ (conjSub w Y) = Y := fun Y => by
          rw [conjSub_conjSub, inv_mul_cancel, conjSub_one]
        rcases hw X hX with h | h
        · left
          calc conjSub w⁻¹ X = conjSub w⁻¹ (conjSub w X) := by rw [h]
            _ = X := hback X
        · rcases hw _ (hinv s hsW X hX) with h' | h'
          · exfalso
            apply hnofix X hX
            have := congrArg (conjSub w⁻¹) (h.trans h'.symm)
            rw [hback, hback] at this
            exact this.symm
          · right
            rw [hss] at h'
            calc conjSub w⁻¹ X = conjSub w⁻¹ (conjSub w (conjSub s X)) := by rw [h']
              _ = conjSub s X := hback _ }
  have hWSt : W ≤ St := by
    rw [hWdef, witnessGroup, Subgroup.closure_le]
    rintro _ ⟨(x | e), rfl⟩
    · exact fun X hX => Or.inr (hlab x X hX)
    · exact fun X hX => hedgepair e X hX
  obtain ⟨w, hw, rfl⟩ := htrans A hA B hB
  exact hWSt hw A hA

/-- Unique decomposition in a product of two commuting subgroups meeting trivially. -/
lemma decomp_unique {Γ : Type} [Group Γ] {A B : Subgroup Γ} (hd : A ⊓ B = ⊥)
    {a a' b b' : Γ} (ha : a ∈ A) (ha' : a' ∈ A) (hb : b ∈ B) (hb' : b' ∈ B)
    (h : a * b = a' * b') : a = a' ∧ b = b' := by
  have hx : a'⁻¹ * a = b' * b⁻¹ := by
    calc a'⁻¹ * a = a'⁻¹ * (a * b) * b⁻¹ := by group
      _ = a'⁻¹ * (a' * b') * b⁻¹ := by rw [h]
      _ = b' * b⁻¹ := by group
  have hmem : a'⁻¹ * a ∈ A ⊓ B := ⟨A.mul_mem (A.inv_mem ha') ha, hx ▸ B.mul_mem hb' (B.inv_mem hb)⟩
  rw [hd, Subgroup.mem_bot] at hmem
  have h1 : a = a' := by
    calc a = a' * (a'⁻¹ * a) := by group
      _ = a' := by rw [hmem, mul_one]
  refine ⟨h1, ?_⟩
  subst h1
  exact mul_left_cancel h

/-- The product set of two commuting subgroups is a subgroup containing their join. -/
lemma mem_sup_decomp {Γ : Type} [Group Γ] {A B : Subgroup Γ}
    (hc : ∀ a ∈ A, ∀ b ∈ B, a * b = b * a) {x : Γ} (hx : x ∈ A ⊔ B) :
    ∃ a ∈ A, ∃ b ∈ B, a * b = x := by
  let P : Subgroup Γ :=
    { carrier := {x | ∃ a ∈ A, ∃ b ∈ B, a * b = x}
      mul_mem' := by
        rintro _ _ ⟨a, ha, b, hb, rfl⟩ ⟨a', ha', b', hb', rfl⟩
        refine ⟨a * a', A.mul_mem ha ha', b * b', B.mul_mem hb hb', ?_⟩
        calc a * a' * (b * b') = a * (a' * b) * b' := by group
          _ = a * (b * a') * b' := by rw [hc a' ha' b hb]
          _ = a * b * (a' * b') := by group
      one_mem' := ⟨1, A.one_mem, 1, B.one_mem, one_mul 1⟩
      inv_mem' := by
        rintro _ ⟨a, ha, b, hb, rfl⟩
        refine ⟨a⁻¹, A.inv_mem ha, b⁻¹, B.inv_mem hb, ?_⟩
        rw [mul_inv_rev]
        have := hc a⁻¹ (A.inv_mem ha) b⁻¹ (B.inv_mem hb)
        exact this }
  have hle : A ⊔ B ≤ P := sup_le (fun a ha => ⟨a, ha, 1, B.one_mem, mul_one a⟩)
    (fun b hb => ⟨1, A.one_mem, b, hb, one_mul b⟩)
  exact hle hx

/-- **Paired case of Theorem 6.1**: the operation is the core of a nonabelian simple group. -/
theorem core_form (hσ : IsPrimitiveSystem G σ) (hedge : G.edgeSet.Nonempty) (o : V)
    (𝒮 : Finset (Subgroup (Equiv.Perm V)))
    (hfac : ∀ A ∈ 𝒮, IsMinNormal A (displacementGroup (vertexLabel σ)) ∧ IsSimpleGroup A ∧
      ∃ a ∈ A, ∃ b ∈ A, a * b ≠ b * a)
    (hcommAB : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, A ≠ B → ∀ a ∈ A, ∀ b ∈ B, a * b = b * a)
    (hind : iSupIndep (fun A : 𝒮 => (A : Subgroup (Equiv.Perm V))))
    (hsup : (⨆ A ∈ 𝒮, A) = displacementGroup (vertexLabel σ))
    (hinv : ∀ h ∈ witnessGroup G IndexKind.full σ, ∀ A ∈ 𝒮, conjSub h A ∈ 𝒮)
    (htrans : ∀ A ∈ 𝒮, ∀ B ∈ 𝒮, ∃ h ∈ witnessGroup G IndexKind.full σ, conjSub h A = B)
    (hnofix : ∀ A ∈ 𝒮, conjSub (vertexLabel σ o) A ≠ A)
    (A : Subgroup (Equiv.Perm V)) (hA : A ∈ 𝒮) :
    FormCore (vertexOp σ) := by
  classical
  have hpair := single_pair hσ hedge o 𝒮 hfac hcommAB hind hsup hinv htrans hnofix
  set N := displacementGroup (vertexLabel σ) with hNdef
  set s := vertexLabel σ o with hsdef
  have hs2 : s * s = 1 := label_sq hσ.1 o
  have hsinv : s⁻¹ = s := inv_eq_of_mul_eq_one_right hs2
  have hsW : s ∈ witnessGroup G IndexKind.full σ := label_mem o
  set sA := conjSub s A
  have hsA : sA ∈ 𝒮 := hinv s hsW A hA
  have hAsA : A ≠ sA := (hnofix A hA).symm
  have hcAB : ∀ a ∈ A, ∀ b ∈ sA, a * b = b * a := hcommAB A hA sA hsA hAsA
  have hd : A ⊓ sA = ⊥ := inf_eq_bot_of_ne (hfac A hA).1 (hfac sA hsA).1 hAsA
  have hNeq : N = A ⊔ sA := by
    rw [← hsup]
    apply le_antisymm
    · apply iSup₂_le
      intro X hX
      rcases hpair A hA X hX with rfl | rfl
      · exact le_sup_left
      · exact le_sup_right
    · exact sup_le (le_iSup₂_of_le A hA le_rfl) (le_iSup₂_of_le sA hsA le_rfl)
  have hconjA : ∀ {z}, z ∈ A → s * z * s⁻¹ ∈ sA := fun hz => by
    rw [mem_conjSub]; convert hz using 1; group
  have hconjsA : ∀ {z}, z ∈ sA → s * z * s⁻¹ ∈ A := fun hz => by
    have := (mem_conjSub).mp hz
    rw [hsinv] at this ⊢
    exact this
  have htr := transitive_of_normal hσ displacement_le_W (displacement_ne_bot hσ.1 hedge)
    (displacement_normal hσ.1)
  have hANn : ∀ {a b}, a ∈ A → b ∈ sA → a * b ∈ N := fun ha hb => by
    rw [hNeq]; exact Subgroup.mul_mem _ (Subgroup.mem_sup_left ha) (Subgroup.mem_sup_right hb)
  -- the coset criterion
  have key : ∀ {a a' b b'}, a ∈ A → a' ∈ A → b ∈ sA → b' ∈ sA →
      ((a * b) o = (a' * b') o ↔ a * (s * b * s⁻¹)⁻¹ = a' * (s * b' * s⁻¹)⁻¹) := by
    intro a a' b b' ha ha' hb hb'
    rw [orbit_eq_iff hσ hedge o (hANn ha hb) (hANn ha' hb')]
    set α := a⁻¹ * a'
    set β := b⁻¹ * b'
    have hα : α ∈ A := A.mul_mem (A.inv_mem ha) ha'
    have hβ : β ∈ sA := sA.mul_mem (sA.inv_mem hb) hb'
    have hprod : (a * b)⁻¹ * (a' * b') = α * β := by
      calc (a * b)⁻¹ * (a' * b') = b⁻¹ * α * b' := by simp only [α]; group
        _ = α * b⁻¹ * b' := by rw [← hcAB α hα b⁻¹ (sA.inv_mem hb)]
        _ = α * β := by simp only [β]; group
    have hconjprod : s * (α * β) * s⁻¹ = (s * β * s⁻¹) * (s * α * s⁻¹) := by
      calc s * (α * β) * s⁻¹ = (s * α * s⁻¹) * (s * β * s⁻¹) := by group
        _ = (s * β * s⁻¹) * (s * α * s⁻¹) := (hcAB _ (hconjsA hβ) _ (hconjA hα)).symm
    rw [hprod, hconjprod]
    constructor
    · intro heq
      obtain ⟨h1, -⟩ := decomp_unique hd hα (hconjsA hβ) hβ (hconjA hα) heq.symm
      simp only [α, β] at h1
      calc a * (s * b * s⁻¹)⁻¹ = a * (s * (b⁻¹ * b') * s⁻¹) * (s * b' * s⁻¹)⁻¹ := by group
        _ = a * (a⁻¹ * a') * (s * b' * s⁻¹)⁻¹ := by rw [← h1]
        _ = a' * (s * b' * s⁻¹)⁻¹ := by group
    · intro heq
      have hx : a⁻¹ * a' = (s * b * s⁻¹)⁻¹ * (s * b' * s⁻¹) := by
        calc a⁻¹ * a' = a⁻¹ * (a' * (s * b' * s⁻¹)⁻¹) * (s * b' * s⁻¹) := by group
          _ = a⁻¹ * (a * (s * b * s⁻¹)⁻¹) * (s * b' * s⁻¹) := by rw [heq]
          _ = (s * b * s⁻¹)⁻¹ * (s * b' * s⁻¹) := by group
      have h1 : s * β * s⁻¹ = α := by
        simp only [α, β]; rw [hx]; group
      have h2 : s * α * s⁻¹ = β := by
        calc s * α * s⁻¹ = s * (s * β * s⁻¹) * s⁻¹ := by rw [h1]
          _ = (s * s) * β * (s⁻¹ * s⁻¹) := by group
          _ = β := by rw [← mul_inv_rev, hs2]; group
      rw [h1, h2]
  -- representatives and the map to `A`
  have hdec : ∀ x : V, ∃ a ∈ A, ∃ b ∈ sA, (a * b) o = x := by
    intro x
    obtain ⟨n, hn, rfl⟩ := htr o x
    have hn' : n ∈ A ⊔ sA := hNeq ▸ hn
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_sup_decomp hcAB hn'
    exact ⟨a, ha, b, hb, rfl⟩
  choose ax hax bx hbx hxo using hdec
  have hsbA : ∀ {b}, b ∈ sA → (s * b * s⁻¹)⁻¹ ∈ A := fun hb => A.inv_mem (hconjsA hb)
  let e0 : V → A := fun x => ⟨ax x * (s * bx x * s⁻¹)⁻¹, A.mul_mem (hax x) (hsbA (hbx x))⟩
  have he0 : ∀ {a b}, a ∈ A → b ∈ sA → (e0 ((a * b) o) : Equiv.Perm V) = a * (s * b * s⁻¹)⁻¹ :=
    fun ha hb => (key (hax _) ha (hbx _) hb).mp (hxo _)
  have hinj : Function.Injective e0 := by
    intro x y hxy
    rw [← hxo x, ← hxo y]
    exact (key (hax x) (hax y) (hbx x) (hbx y)).mpr (congrArg Subtype.val hxy)
  have hsurj : Function.Surjective e0 := by
    intro z
    refine ⟨(z.val * 1) o, Subtype.ext ?_⟩
    rw [he0 z.property sA.one_mem]
    group
  let e : V ≃ A := Equiv.ofBijective e0 ⟨hinj, hsurj⟩
  obtain ⟨-, hAsimple, ⟨x₁, hx₁, x₂, hx₂, hx12⟩⟩ := hfac A hA
  have hT : IsNonabelianFiniteSimple A :=
    ⟨inferInstance, hAsimple, ⟨⟨x₁, hx₁⟩, ⟨x₂, hx₂⟩, fun h => hx12 (congrArg Subtype.val h)⟩⟩
  have hss' : ∀ z, s * (s * z * s⁻¹) * s⁻¹ = z := fun z => by
    calc s * (s * z * s⁻¹) * s⁻¹ = (s * s) * z * (s⁻¹ * s⁻¹) := by group
      _ = z := by rw [← mul_inv_rev, hs2]; group
  refine ⟨A, inferInstance, hT, e, fun x y => ?_⟩
  set a := ax x
  set b := bx x
  set a' := ax y
  set b' := bx y
  have ha := hax x
  have hb := hbx x
  have ha' := hax y
  have hb' := hbx y
  have hop := op_coset hσ.1 o (m := a' * b') (displacement_le_W (hANn ha hb))
  rw [hxo x, hxo y] at hop
  set α := a⁻¹ * a'
  set β := b⁻¹ * b'
  have hα : α ∈ A := A.mul_mem (A.inv_mem ha) ha'
  have hβ : β ∈ sA := sA.mul_mem (sA.inv_mem hb) hb'
  have hprod : (a * b)⁻¹ * (a' * b') = α * β := by
    calc (a * b)⁻¹ * (a' * b') = b⁻¹ * α * b' := by simp only [α]; group
      _ = α * b⁻¹ * b' := by rw [← hcAB α hα b⁻¹ (sA.inv_mem hb)]
      _ = α * β := by simp only [β]; group
  have hw : a * b * (s * ((a * b)⁻¹ * (a' * b')) * s⁻¹) =
      (a * (s * β * s⁻¹)) * (b * (s * α * s⁻¹)) := by
    rw [hprod]
    calc a * b * (s * (α * β) * s⁻¹) = a * b * ((s * α * s⁻¹) * (s * β * s⁻¹)) := by group
      _ = a * b * ((s * β * s⁻¹) * (s * α * s⁻¹)) := by
        rw [hcAB _ (hconjsA hβ) _ (hconjA hα)]
      _ = a * (b * (s * β * s⁻¹)) * (s * α * s⁻¹) := by group
      _ = a * ((s * β * s⁻¹) * b) * (s * α * s⁻¹) := by
        rw [← hcAB _ (hconjsA hβ) b hb]
      _ = (a * (s * β * s⁻¹)) * (b * (s * α * s⁻¹)) := by group
  rw [hw] at hop
  apply Subtype.ext
  show (e0 (vertexOp σ x y) : Equiv.Perm V) = (e0 x : Equiv.Perm V) * (e0 y : Equiv.Perm V)⁻¹ *
    (e0 x : Equiv.Perm V)
  rw [hop, he0 (A.mul_mem ha (hconjsA hβ)) (sA.mul_mem hb (hconjA hα))]
  calc a * (s * β * s⁻¹) * (s * (b * (s * α * s⁻¹)) * s⁻¹)⁻¹
      = a * (s * β * s⁻¹) * ((s * b * s⁻¹) * (s * (s * α * s⁻¹) * s⁻¹))⁻¹ := by group
    _ = a * (s * β * s⁻¹) * ((s * b * s⁻¹) * α)⁻¹ := by rw [hss']
    _ = a * (s * b * s⁻¹)⁻¹ * (a' * (s * b' * s⁻¹)⁻¹)⁻¹ * (a * (s * b * s⁻¹)⁻¹) := by
      simp only [α, β]; group

end Main

end RSGPaper.CoarseCore


-- ===== Work_OpInv =====

set_option autoImplicit false

/-! Invariants of label families under operation isomorphisms. -/

namespace RSGPaper.OpInv

open RSGPaper MinNormal

/-! ### Subgroups under a group isomorphism -/

section Map

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] (φ : Γ ≃* Γ')

lemma mem_map_equiv {K : Subgroup Γ} {y : Γ'} : y ∈ K.map φ.toMonoidHom ↔ φ.symm y ∈ K := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    simpa using hx
  · intro h
    exact ⟨φ.symm y, h, by simp⟩

lemma conjSub_map (g : Γ) (K : Subgroup Γ) :
    (conjSub g K).map φ.toMonoidHom = conjSub (φ g) (K.map φ.toMonoidHom) := by
  ext y
  rw [mem_map_equiv, mem_conjSub, mem_conjSub, mem_map_equiv]
  simp only [map_mul, map_inv, MulEquiv.symm_apply_apply]

lemma map_le_iff {K L : Subgroup Γ} : K.map φ.toMonoidHom ≤ L.map φ.toMonoidHom ↔ K ≤ L := by
  constructor
  · intro h x hx
    have := h ⟨x, hx, rfl⟩
    rw [mem_map_equiv] at this
    simpa using this
  · exact Subgroup.map_mono

lemma map_symm_map (K : Subgroup Γ) :
    (K.map φ.toMonoidHom).map φ.symm.toMonoidHom = K := by
  ext x
  rw [mem_map_equiv, MulEquiv.symm_symm, mem_map_equiv]
  simp

lemma map_eq_bot_iff {K : Subgroup Γ} : K.map φ.toMonoidHom = ⊥ ↔ K = ⊥ := by
  constructor
  · intro h
    rw [eq_bot_iff]
    intro x hx
    have : φ x ∈ K.map φ.toMonoidHom := ⟨x, hx, rfl⟩
    rw [h, Subgroup.mem_bot] at this
    rw [Subgroup.mem_bot]
    simpa using congrArg φ.symm this
  · rintro rfl
    exact Subgroup.map_bot _

lemma isMinNormal_map {K H : Subgroup Γ} (hK : IsMinNormal K H) :
    IsMinNormal (K.map φ.toMonoidHom) (H.map φ.toMonoidHom) := by
  obtain ⟨hKH, hK1, hKn, hKmin⟩ := hK
  refine ⟨Subgroup.map_mono hKH, fun h => hK1 ((map_eq_bot_iff φ).mp h), ?_, ?_⟩
  · intro h hh m hm
    rw [mem_map_equiv] at hh hm ⊢
    simpa using hKn _ hh _ hm
  · intro L hL hL1 hLn
    have hL' : L.map φ.symm.toMonoidHom ≤ K := by
      intro x hx
      rw [mem_map_equiv, MulEquiv.symm_symm] at hx
      have := hL hx
      rw [mem_map_equiv] at this
      simpa using this
    have hL1' : L.map φ.symm.toMonoidHom ≠ ⊥ := fun h => hL1 ((map_eq_bot_iff φ.symm).mp h)
    have hLn' : ∀ h ∈ H, ∀ k ∈ L.map φ.symm.toMonoidHom, h * k * h⁻¹ ∈ L.map φ.symm.toMonoidHom := by
      intro h hh k hk
      rw [mem_map_equiv, MulEquiv.symm_symm] at hk ⊢
      have := hLn (φ h) ⟨h, hh, rfl⟩ _ hk
      simpa using this
    have := hKmin _ hL' hL1' hLn'
    rw [← this]
    ext y
    rw [mem_map_equiv, mem_map_equiv, MulEquiv.symm_symm]
    simp

end Map

/-! ### Transport of labels -/

section Transport

variable {X Y : Type} (s : X → Equiv.Perm X) (e : X ≃ Y)

/-- The labels transported to `Y`. -/
def tlab (y : Y) : Equiv.Perm Y := e.permCongrHom (s (e.symm y))

lemma tlab_apply (y z : Y) : tlab s e y z = e (s (e.symm y) (e.symm z)) := rfl

lemma tlab_e (x : X) : tlab s e (e x) = e.permCongrHom (s x) := by
  simp [tlab]

lemma dis_map :
    (displacementGroup s).map e.permCongrHom.toMonoidHom = displacementGroup (tlab s e) := by
  rw [displacementGroup, displacementGroup, MonoidHom.map_closure]
  congr 1
  ext g
  simp only [Set.mem_image, Set.mem_range, Prod.exists]
  constructor
  · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
    refine ⟨e x, e y, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, map_mul, tlab_e]
  · rintro ⟨x', y', rfl⟩
    refine ⟨_, ⟨e.symm x', e.symm y', rfl⟩, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, map_mul, tlab]

end Transport

end RSGPaper.OpInv


-- ===== Work_OpForms =====

set_option autoImplicit false

namespace RSGPaper.OpForms

open scoped commutatorElement

open RSGPaper MinNormal RSGPaper.OpInv

lemma pinv_r {X : Type} (π : Equiv.Perm X) (z : X) : π (π⁻¹ z) = z := π.apply_symm_apply z

/-! ### Affine operations: the displacement group is abelian -/

lemma affine_dis_comm {p d : ℕ} (L : (Fin d → ZMod p) → Equiv.Perm (Fin d → ZMod p))
    (hL : ∀ y z, L y z = 2 • y - z) :
    ∀ g ∈ displacementGroup L, ∀ h ∈ displacementGroup L, g * h = h * g := by
  apply comm_of_closure
  rintro _ ⟨⟨x, y⟩, rfl⟩ _ ⟨⟨x', y'⟩, rfl⟩
  apply Equiv.ext
  intro z
  simp only [Equiv.Perm.mul_apply, hL]
  abel

/-! ### Core operations -/

section Core

variable {T : Type} [Group T]

lemma perfect (hT : IsNonabelianFiniteSimple T) : commutator T = ⊤ := by
  obtain ⟨-, hsimple, a, b, hab⟩ := hT
  rcases hsimple.eq_bot_or_eq_top_of_normal (commutator T) inferInstance with h | h
  · exfalso
    apply hab
    have : ⁅a, b⁆ ∈ commutator T := Subgroup.commutator_mem_commutator (Subgroup.mem_top a) (Subgroup.mem_top b)
    rw [h, Subgroup.mem_bot, commutatorElement_def] at this
    calc a * b = a * b * a⁻¹ * b⁻¹ * (b * a) := by group
      _ = b * a := by rw [this, one_mul]
  · exact h

/-- Left multiplication. -/
def lmul : T →* Equiv.Perm T := MulAction.toPermHom T T

lemma lmul_apply (g z : T) : lmul g z = g * z := rfl

lemma lmul_inj : Function.Injective (lmul (T := T)) := by
  intro g h hgh
  have := congrArg (fun π : Equiv.Perm T => π 1) hgh
  simpa [lmul_apply] using this

theorem core_facts (hT : IsNonabelianFiniteSimple T) (L : T → Equiv.Perm T)
    (hL : ∀ y z, L y z = y * z⁻¹ * y) :
    ∃ K : Subgroup (Equiv.Perm T), IsMinNormal K (displacementGroup L) ∧
      (∃ a ∈ K, ∃ b ∈ K, a * b ≠ b * a) ∧ ∃ y, conjSub (L y) K ≠ K := by
  classical
  set D := displacementGroup L
  -- `D` consists of maps `z ↦ u z v`
  let LR : Subgroup (Equiv.Perm T) :=
    { carrier := {π | ∃ u v : T, ∀ z, π z = u * z * v}
      mul_mem' := by
        rintro π π' ⟨u, v, h⟩ ⟨u', v', h'⟩
        exact ⟨u * u', v' * v, fun z => by simp only [Equiv.Perm.mul_apply, h, h']; group⟩
      one_mem' := ⟨1, 1, fun z => by simp⟩
      inv_mem' := by
        rintro π ⟨u, v, h⟩
        refine ⟨u⁻¹, v⁻¹, fun z => ?_⟩
        apply π.injective
        rw [pinv_r, h]
        group }
  have hDLR : D ≤ LR := by
    show Subgroup.closure _ ≤ LR
    rw [Subgroup.closure_le]
    rintro _ ⟨⟨a, b⟩, rfl⟩
    exact ⟨a * b⁻¹, b⁻¹ * a, fun z => by simp only [Equiv.Perm.mul_apply, hL]; group⟩
  set K := (lmul (T := T)).range
  -- `K ≤ D`
  have hcomm_mem : ∀ a c : T, lmul ⁅a, c⁆ ∈ D := by
    intro a c
    set b := c⁻¹
    have h1 : L a * L b ∈ D := Subgroup.subset_closure ⟨(a, b), rfl⟩
    have h2 : L (b⁻¹ * a) * L 1 ∈ D := Subgroup.subset_closure ⟨(b⁻¹ * a, 1), rfl⟩
    have hX : lmul ⁅a, c⁆ * (L (b⁻¹ * a) * L 1) = L a * L b := by
      apply Equiv.ext
      intro z
      simp only [Equiv.Perm.mul_apply, hL, lmul_apply, commutatorElement_def, b]
      group
    rw [eq_mul_inv_of_mul_eq hX]
    exact D.mul_mem h1 (D.inv_mem h2)
  have hKD : K ≤ D := by
    rintro _ ⟨g, rfl⟩
    have hg : g ∈ (D.comap (lmul (T := T))) := by
      have hle : commutator T ≤ D.comap (lmul (T := T)) := by
        rw [commutator_eq_closure, Subgroup.closure_le]
        rintro _ ⟨g₁, g₂, rfl⟩
        exact hcomm_mem g₁ g₂
      rw [perfect hT] at hle
      exact hle trivial
    exact hg
  -- `K` is normalized by `D`
  have hKn : ∀ h ∈ D, ∀ k ∈ K, h * k * h⁻¹ ∈ K := by
    rintro h hh _ ⟨g, rfl⟩
    obtain ⟨u, v, huv⟩ := hDLR hh
    refine ⟨u * g * u⁻¹, ?_⟩
    apply Equiv.ext
    intro z
    show u * g * u⁻¹ * z = (h * lmul g * h⁻¹) z
    have hinv : h⁻¹ z = u⁻¹ * z * v⁻¹ := by
      apply h.injective; rw [pinv_r, huv]; group
    rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hinv, lmul_apply, huv]
    group
  obtain ⟨-, hsimple, a, b, hab⟩ := hT
  have hK1 : K ≠ ⊥ := by
    intro h
    have : lmul a ∈ K := ⟨a, rfl⟩
    rw [h, Subgroup.mem_bot] at this
    have ha : a = 1 := lmul_inj (this.trans (map_one _).symm)
    exact hab (by rw [ha, one_mul, mul_one])
  refine ⟨K, ⟨hKD, hK1, hKn, ?_⟩, ⟨lmul a, ⟨a, rfl⟩, lmul b, ⟨b, rfl⟩, ?_⟩, 1, ?_⟩
  · -- minimality
    intro M hMK hM1 hMn
    let M' := M.comap (lmul (T := T))
    have hM'n : M'.Normal := ⟨fun n hn g => by
      show lmul (g * n * g⁻¹) ∈ M
      rw [map_mul, map_mul, map_inv]
      exact hMn _ (hKD ⟨g, rfl⟩) _ hn⟩
    rcases hsimple.eq_bot_or_eq_top_of_normal M' hM'n with h | h
    · exfalso
      apply hM1
      rw [eq_bot_iff]
      intro x hx
      obtain ⟨g, rfl⟩ := hMK hx
      have : g ∈ M' := hx
      rw [h, Subgroup.mem_bot] at this
      rw [this, map_one]
      exact Subgroup.one_mem _
    · apply le_antisymm hMK
      rintro _ ⟨g, rfl⟩
      have : g ∈ M' := by rw [h]; trivial
      exact this
  · intro h
    exact hab (lmul_inj (by rw [map_mul, map_mul]; exact h))
  · -- the inversion label does not normalize `K`
    intro hK
    have hL1 : ∀ z, L 1 z = z⁻¹ := fun z => by rw [hL]; group
    have hmem : L 1 * lmul a * (L 1)⁻¹ ∈ K := by
      rw [← hK, mem_conjSub]
      have : (L 1)⁻¹ * (L 1 * lmul a * (L 1)⁻¹) * L 1 = lmul a := by group
      rw [this]
      exact ⟨a, rfl⟩
    obtain ⟨h, hh⟩ := hmem
    have hL1inv : ∀ z, (L 1)⁻¹ z = z⁻¹ := by
      intro z; apply (L 1).injective; rw [pinv_r, hL1, inv_inv]
    have hz : ∀ z, h * z = z * a⁻¹ := by
      intro z
      have := congrArg (fun π : Equiv.Perm T => π z) hh
      simp only [Equiv.Perm.mul_apply, lmul_apply, hL1inv, hL1] at this
      rw [this]; group
    have h1 := hz 1
    rw [mul_one, one_mul] at h1
    have hcen : ∀ z, a⁻¹ * z = z * a⁻¹ := fun z => by
      have := hz z
      rw [h1] at this
      exact this
    apply hab
    have := hcen b
    calc a * b = a * (a⁻¹ * b) * a := by rw [this]; group
      _ = b * a := by group

end Core

end RSGPaper.OpForms


-- ===== Work_OpClass =====

set_option autoImplicit false

namespace RSGPaper.OpClass

open RSGPaper MinNormal RSGPaper.OpInv RSGPaper.OpForms

variable {T : Type} [Group T] (a : MulAut T) {k : ℕ}


/-- Left multiplication by `g` in coordinate `i`. -/
def mu (i : Fin k) : T →* Equiv.Perm (Fin k → (T ⧸ fixedSubgroup a)) where
  toFun g :=
    { toFun := fun z => Function.update z i (g • z i)
      invFun := fun z => Function.update z i (g⁻¹ • z i)
      left_inv := fun z => by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj]
      right_inv := fun z => by
        funext j
        by_cases hj : j = i
        · subst hj; simp
        · simp [Function.update_of_ne hj] }
  map_one' := by ext z j; by_cases hj : j = i <;> [subst hj; skip] <;> simp [*]
  map_mul' g h := by
    ext z j
    by_cases hj : j = i
    · subst hj; simp [mul_smul]
    · simp [Function.update_of_ne hj]

lemma mu_apply_same (i : Fin k) (g : T) (z : Fin k → (T ⧸ fixedSubgroup a)) : mu a i g z i = g • z i := by
  simp [mu]

lemma mu_apply_ne {i j : Fin k} (h : j ≠ i) (g : T) (z : Fin k → (T ⧸ fixedSubgroup a)) : mu a i g z j = z j := by
  simp [mu, Function.update_of_ne h]

/-- An element acting trivially on all cosets is trivial. -/
lemma core_trivial (hT : IsNonabelianFiniteSimple T) (ha1 : a ≠ 1) {g : T}
    (hg : ∀ u : T, u⁻¹ * g * u ∈ fixedSubgroup a) : g = 1 := by
  obtain ⟨-, hsimple, -⟩ := hT
  have hN : Subgroup.normalClosure {g} ≤ fixedSubgroup a := by
    rw [Subgroup.normalClosure, Subgroup.closure_le]
    intro w hw
    obtain ⟨m', hm', hconjw⟩ := Group.mem_conjugatesOfSet_iff.mp hw
    rw [Set.mem_singleton_iff] at hm'
    subst hm'
    obtain ⟨c, rfl⟩ := isConj_iff.mp hconjw
    have := hg c⁻¹
    rwa [inv_inv] at this
  rcases hsimple.eq_bot_or_eq_top_of_normal _ Subgroup.normalClosure_normal with hb | htop
  · have : g ∈ Subgroup.normalClosure {g} := Subgroup.subset_normalClosure (Set.mem_singleton g)
    rw [hb, Subgroup.mem_bot] at this
    exact this
  · exfalso
    apply ha1
    ext z
    have : z ∈ fixedSubgroup a := hN (by rw [htop]; trivial)
    exact this

lemma mu_inj (hT : IsNonabelianFiniteSimple T) (ha1 : a ≠ 1) (i : Fin k) :
    Function.Injective (mu a i) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  apply core_trivial a hT ha1
  intro u
  have := congrArg (fun π : Equiv.Perm (Fin k → (T ⧸ fixedSubgroup a)) => π (fun _ => (u : (T ⧸ fixedSubgroup a))) i) hg
  simp only [mu_apply_same, Equiv.Perm.one_apply] at this
  have h2 : ((g * u : T) : (T ⧸ fixedSubgroup a)) = (u : (T ⧸ fixedSubgroup a)) := this
  rw [QuotientGroup.eq] at h2
  have h3 := (fixedSubgroup a).inv_mem h2
  convert h3 using 1
  group

section Labels

variable (L : (Fin k → (T ⧸ fixedSubgroup a)) → Equiv.Perm (Fin k → (T ⧸ fixedSubgroup a)))
  (hL : ∀ (y z : Fin k → (T ⧸ fixedSubgroup a)) (t u : Fin k → T), (∀ i, y i = (t i : (T ⧸ fixedSubgroup a))) → (∀ i, z i = (u i : (T ⧸ fixedSubgroup a))) →
    ∀ i, L y z i = ((t i * a ((t i)⁻¹ * u i) : T) : (T ⧸ fixedSubgroup a)))
  (haa : ∀ x, a (a x) = x)

/-- Chosen representatives. -/
noncomputable def rep (y : Fin k → (T ⧸ fixedSubgroup a)) (i : Fin k) : T := (y i).out

lemma rep_spec (y : Fin k → (T ⧸ fixedSubgroup a)) (i : Fin k) : (y i) = ((rep a y i : T) : (T ⧸ fixedSubgroup a)) :=
  (QuotientGroup.out_eq' (y i)).symm

include hL haa in
lemma L_invol (y : Fin k → (T ⧸ fixedSubgroup a)) : L y * L y = 1 := by
  apply Equiv.ext
  intro z
  funext i
  set t := rep a y
  set u := rep a z
  have h1 := hL y z t u (rep_spec a y) (rep_spec a z)
  have h2 := hL y (L y z) t (fun j => t j * a ((t j)⁻¹ * u j)) (rep_spec a y) h1 i
  show L y (L y z) i = z i
  rw [h2, rep_spec a z i]
  congr 1
  simp only [← mul_assoc, inv_mul_cancel, one_mul, haa]
  group
  try rfl

include hL haa in
lemma L_inv (y : Fin k → (T ⧸ fixedSubgroup a)) : (L y)⁻¹ = L y :=
  inv_eq_of_mul_eq_one_right (L_invol a L hL haa y)

include hL haa in
/-- Conjugating a coordinate multiplication by a label. -/
lemma conj_mu (y : Fin k → (T ⧸ fixedSubgroup a)) (i : Fin k) (g : T) :
    L y * mu a i g * (L y)⁻¹ =
      mu a i (rep a y i * (a (rep a y i))⁻¹ * a g * (rep a y i * (a (rep a y i))⁻¹)⁻¹) := by
  rw [L_inv a L hL haa]
  apply Equiv.ext
  intro z
  funext j
  set t := rep a y
  set u := rep a z
  have h1 := hL y z t u (rep_spec a y) (rep_spec a z)
  set v : Fin k → T := fun j => t j * a ((t j)⁻¹ * u j)
  -- representatives of `mu i g (L y z)`
  set v' : Fin k → T := fun j => if j = i then g * v j else v j
  have hv' : ∀ j, mu a i g (L y z) j = ((v' j : T) : (T ⧸ fixedSubgroup a)) := by
    intro j
    by_cases hj : j = i
    · subst hj
      rw [mu_apply_same, h1]
      simp only [v', if_pos rfl]
      rfl
    · rw [mu_apply_ne a hj, h1]
      simp only [v', if_neg hj]
      rfl
  have h2 := hL y (mu a i g (L y z)) t v' (rep_spec a y) hv' j
  show L y (mu a i g (L y z)) j = _
  rw [h2]
  by_cases hj : j = i
  · subst hj
    rw [mu_apply_same, rep_spec a z j]
    simp only [v', v, if_pos rfl]
    show ((t j * a ((t j)⁻¹ * (g * (t j * a ((t j)⁻¹ * u j)))) : T) : (T ⧸ fixedSubgroup a)) =
      (((t j * (a (t j))⁻¹ * a g * (t j * (a (t j))⁻¹)⁻¹) * u j : T) : (T ⧸ fixedSubgroup a))
    congr 1
    simp only [map_mul, map_inv, haa]
    group
  · rw [mu_apply_ne a hj, rep_spec a z j]
    simp only [v', v, if_neg hj]
    congr 1
    simp only [← mul_assoc, inv_mul_cancel, one_mul, haa]
    group
    try rfl

include hL haa in
/-- A product of two labels multiplies coordinatewise. -/
lemma LL_apply (y y' z : Fin k → (T ⧸ fixedSubgroup a)) (t t' : Fin k → T) (ht : ∀ i, y i = (t i : (T ⧸ fixedSubgroup a)))
    (ht' : ∀ i, y' i = (t' i : (T ⧸ fixedSubgroup a))) (i : Fin k) :
    (L y * L y') z i = ((t i * (a (t i))⁻¹ * a (t' i) * (t' i)⁻¹ : T) • z i) := by
  set u := rep a z
  have h1 := hL y' z t' u ht' (rep_spec a z)
  have h2 := hL y (L y' z) t (fun j => t' j * a ((t' j)⁻¹ * u j)) ht h1 i
  show L y (L y' z) i = _
  rw [h2, rep_spec a z i]
  show _ = (((t i * (a (t i))⁻¹ * a (t' i) * (t' i)⁻¹) * u i : T) : (T ⧸ fixedSubgroup a))
  congr 1
  simp only [map_mul, map_inv, haa]
  group

/-- The group of coordinatewise left multiplications. -/
def LamG : Subgroup (Equiv.Perm (Fin k → (T ⧸ fixedSubgroup a))) where
  carrier := {π | ∃ g : Fin k → T, ∀ z j, π z j = g j • z j}
  mul_mem' := by
    rintro π π' ⟨g, hg⟩ ⟨g', hg'⟩
    exact ⟨g * g', fun z j => by
      rw [Equiv.Perm.mul_apply, hg, hg', Pi.mul_apply, mul_smul]⟩
  one_mem' := ⟨1, fun z j => by simp⟩
  inv_mem' := by
    rintro π ⟨g, hg⟩
    refine ⟨g⁻¹, fun z j => ?_⟩
    have := hg (π⁻¹ z) j
    rw [pinv_r] at this
    rw [Pi.inv_apply, this, inv_smul_smul]

lemma conj_LamG {π : Equiv.Perm (Fin k → (T ⧸ fixedSubgroup a))} {g : Fin k → T} (hg : ∀ z j, π z j = g j • z j)
    (i : Fin k) (h : T) : π * mu a i h * π⁻¹ = mu a i (g i * h * (g i)⁻¹) := by
  have hinv : ∀ z j, π⁻¹ z j = (g j)⁻¹ • z j := by
    intro z j
    have := hg (π⁻¹ z) j
    rw [pinv_r] at this
    rw [this, inv_smul_smul]
  ext z j
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hg]
  by_cases hj : j = i
  · subst hj
    rw [mu_apply_same, mu_apply_same, hinv, ← mul_smul, ← mul_smul]
  · rw [mu_apply_ne a hj, mu_apply_ne a hj, hinv, smul_inv_smul]

lemma center_trivial' (hT : IsNonabelianFiniteSimple T) {g : T} (hg : ∀ h : T, g * h = h * g) :
    g = 1 := by
  obtain ⟨-, hsimple, x, y, hxy⟩ := hT
  have hc : Subgroup.center T = ⊥ := by
    rcases hsimple.eq_bot_or_eq_top_of_normal (Subgroup.center T) inferInstance with h | h
    · exact h
    · exfalso
      apply hxy
      have : y ∈ Subgroup.center T := by rw [h]; trivial
      exact Subgroup.mem_center_iff.mp this x
  have : g ∈ Subgroup.center T := Subgroup.mem_center_iff.mpr fun h => (hg h).symm
  rw [hc, Subgroup.mem_bot] at this
  exact this

include hL haa in
/-- **Structure of the displacement group of `(T ⧸ fixedSubgroup a)(T,a)^k`.** -/
theorem class_structure (hT : IsNonabelianFiniteSimple T) (ha1 : a ≠ 1) :
    (∀ i, IsMinNormal (mu a i).range (displacementGroup L)) ∧
    (∀ K, IsMinNormal K (displacementGroup L) → ∃ i, K = (mu a i).range) ∧
    Function.Injective (fun i : Fin k => (mu a i).range) := by
  classical
  set D := displacementGroup L
  have hDL : D ≤ LamG a := by
    show Subgroup.closure _ ≤ _
    rw [Subgroup.closure_le]
    rintro _ ⟨⟨y, y'⟩, rfl⟩
    exact ⟨fun i => rep a y i * (a (rep a y i))⁻¹ * a (rep a y' i) * (rep a y' i)⁻¹,
      fun z i => LL_apply a L hL haa y y' z _ _ (rep_spec a y) (rep_spec a y') i⟩
  -- each coordinate factor lies in `D`
  have hΛD : ∀ i, (mu a i).range ≤ D := by
    intro i
    set S := D.comap (mu a i)
    have hgen : ∀ t : T, t * (a t)⁻¹ ∈ S := by
      intro t
      let tt : Fin k → T := fun j => if j = i then t else 1
      have hmem : L (fun j => ((tt j : T) : (T ⧸ fixedSubgroup a))) * L (fun _ => ((1 : T) : (T ⧸ fixedSubgroup a))) ∈ D :=
        Subgroup.subset_closure ⟨(_, _), rfl⟩
      have heq : L (fun j => ((tt j : T) : (T ⧸ fixedSubgroup a))) * L (fun _ => ((1 : T) : (T ⧸ fixedSubgroup a))) =
          mu a i (t * (a t)⁻¹) := by
        ext z j
        rw [LL_apply a L hL haa _ _ z tt (fun _ => 1) (fun _ => rfl) (fun _ => rfl) j]
        by_cases hj : j = i
        · subst hj
          rw [mu_apply_same]
          simp only [tt, if_pos rfl, map_one, inv_one, mul_one]
        · rw [mu_apply_ne a hj]
          simp only [tt, if_neg hj, map_one, inv_one, mul_one, one_smul]
      show mu a i (t * (a t)⁻¹) ∈ D
      rw [← heq]; exact hmem
    have hconj : ∀ v t : T, v * (t * (a t)⁻¹) * v⁻¹ ∈ S := by
      intro v t
      have : v * (t * (a t)⁻¹) * v⁻¹ = (v * t) * (a (v * t))⁻¹ * (v * (a v)⁻¹)⁻¹ := by
        simp only [map_mul]; group
      rw [this]
      exact S.mul_mem (hgen _) (S.inv_mem (hgen v))
    have hN : Subgroup.normalClosure (Set.range fun t : T => t * (a t)⁻¹) ≤ S := by
      rw [Subgroup.normalClosure, Subgroup.closure_le]
      intro w hw
      obtain ⟨m', ⟨t, rfl⟩, hconjw⟩ := Group.mem_conjugatesOfSet_iff.mp hw
      obtain ⟨c, rfl⟩ := isConj_iff.mp hconjw
      exact hconj c t
    obtain ⟨-, hsimple, -⟩ := hT
    rcases hsimple.eq_bot_or_eq_top_of_normal _ Subgroup.normalClosure_normal with hb | htop
    · exfalso
      apply ha1
      ext z
      have : z * (a z)⁻¹ ∈ Subgroup.normalClosure (Set.range fun t : T => t * (a t)⁻¹) :=
        Subgroup.subset_normalClosure ⟨z, rfl⟩
      rw [hb, Subgroup.mem_bot, mul_inv_eq_one] at this
      exact this.symm
    · rintro _ ⟨g, rfl⟩
      have : g ∈ S := hN (by rw [htop]; trivial)
      exact this
  -- each factor is normalized by `D`
  have hΛn : ∀ i, ∀ h ∈ D, ∀ m ∈ (mu a i).range, h * m * h⁻¹ ∈ (mu a i).range := by
    rintro i h hh _ ⟨g, rfl⟩
    obtain ⟨gg, hgg⟩ := hDL hh
    rw [conj_LamG a hgg i g]
    exact ⟨_, rfl⟩
  have hT' := hT
  obtain ⟨hfin, hsimple, x₀, y₀, hxy₀⟩ := hT'
  have hmin : ∀ i, IsMinNormal (mu a i).range D := by
    intro i
    refine ⟨hΛD i, ?_, hΛn i, ?_⟩
    · intro hb
      have : mu a i x₀ ∈ (mu a i).range := ⟨x₀, rfl⟩
      rw [hb, Subgroup.mem_bot] at this
      have hx : x₀ = 1 := mu_inj a hT ha1 i (this.trans (map_one _).symm)
      exact hxy₀ (by rw [hx, one_mul, mul_one])
    · intro M hMK hM1 hMn
      let M' := M.comap (mu a i)
      have hM'n : M'.Normal := ⟨fun n hn g => by
        show mu a i (g * n * g⁻¹) ∈ M
        rw [map_mul, map_mul, map_inv]
        exact hMn _ (hΛD i ⟨g, rfl⟩) _ hn⟩
      rcases hsimple.eq_bot_or_eq_top_of_normal M' hM'n with h | h
      · exfalso
        apply hM1
        rw [eq_bot_iff]
        intro x hx
        obtain ⟨g, rfl⟩ := hMK hx
        have : g ∈ M' := hx
        rw [h, Subgroup.mem_bot] at this
        rw [this, map_one]
        exact Subgroup.one_mem _
      · apply le_antisymm hMK
        rintro _ ⟨g, rfl⟩
        have : g ∈ M' := by rw [h]; trivial
        exact this
  refine ⟨hmin, ?_, ?_⟩
  · intro K hK
    by_contra hne
    push Not at hne
    have hdisj : ∀ i, K ⊓ (mu a i).range = ⊥ := by
      intro i
      by_contra h
      have hn : Normalized (K ⊓ (mu a i).range) D :=
        fun m hm x hx => ⟨hK.2.2.1 m hm x hx.1, hΛn i m hm x hx.2⟩
      have hKA := hK.2.2.2 _ inf_le_left h hn
      have hKle : K ≤ (mu a i).range := by rw [← hKA]; exact inf_le_right
      exact hne i ((hmin i).2.2.2 K hKle hK.2.1 hK.2.2.1)
    apply hK.2.1
    rw [eq_bot_iff]
    intro π hπ
    rw [Subgroup.mem_bot]
    obtain ⟨g, hg⟩ := hDL (hK.1 hπ)
    have hgi : ∀ i, g i = 1 := by
      intro i
      apply center_trivial' hT
      intro h
      have hc := commute_of_disjoint hK.2.2.1 (hΛn i) hK.1 (hΛD i) (hdisj i) π hπ (mu a i h)
        ⟨h, rfl⟩
      have : π * mu a i h * π⁻¹ = mu a i h := by rw [hc]; group
      rw [conj_LamG a hg i h] at this
      have := mu_inj a hT ha1 i this
      calc g i * h = g i * h * (g i)⁻¹ * g i := by group
        _ = h * g i := by rw [this]
    ext z j
    rw [hg, hgi, one_smul]
    rfl
  · intro i j hij
    by_contra hne
    simp only at hij
    have hmem : mu a i x₀ ∈ (mu a j).range := hij ▸ ⟨x₀, rfl⟩
    obtain ⟨h, hh⟩ := hmem
    have hx : x₀ = 1 := by
      apply core_trivial a hT ha1
      intro u
      have := congrArg (fun π : Equiv.Perm (Fin k → (T ⧸ fixedSubgroup a)) => π (fun _ => (u : (T ⧸ fixedSubgroup a))) i) hh
      simp only [mu_apply_same, mu_apply_ne a hne] at this
      have h2 : (u : (T ⧸ fixedSubgroup a)) = ((x₀ * u : T) : (T ⧸ fixedSubgroup a)) := this
      rw [QuotientGroup.eq] at h2
      convert h2 using 1
      group
    exact hxy₀ (by rw [hx, one_mul, mul_one])

end Labels

end RSGPaper.OpClass


-- ===== Work_CoarseFinal =====

open RSGRecognition

set_option autoImplicit false

namespace RSGPaper.CoarseFinal

open RSGPaper MinNormal RSGPaper.OpInv RSGPaper.OpForms RSGPaper.OpClass

variable {X : Type} (s : X → Equiv.Perm X)

lemma dis_eq_map {Y : Type} (e : X ≃ Y) :
    displacementGroup s = (displacementGroup (tlab s e)).map e.permCongrHom.symm.toMonoidHom := by
  rw [← dis_map s e, map_symm_map]

lemma tlab_symm {Y : Type} (e : X ≃ Y) (x : X) : e.permCongrHom.symm (tlab s e (e x)) = s x := by
  rw [tlab_e, MulEquiv.symm_apply_apply]

/-! ### Affine -/

lemma dis_comm_of_affine (h : FormAffine (fun x y => s x y)) :
    ∀ g ∈ displacementGroup s, ∀ h ∈ displacementGroup s, g * h = h * g := by
  obtain ⟨p, d, -, -, -, e, he⟩ := h
  have hL : ∀ y z, tlab s e y z = 2 • y - z := by
    intro y z
    rw [tlab_apply]
    have := he (e.symm y) (e.symm z)
    simp only [Equiv.apply_symm_apply] at this
    exact this
  have hc := affine_dis_comm (tlab s e) hL
  rw [dis_eq_map s e]
  rintro _ ⟨g, hg, rfl⟩ _ ⟨h, hh, rfl⟩
  rw [← map_mul, ← map_mul, hc g hg h hh]

/-! ### Core -/

lemma core_X (h : FormCore (fun x y => s x y)) :
    ∃ K : Subgroup (Equiv.Perm X), IsMinNormal K (displacementGroup s) ∧
      (∃ a ∈ K, ∃ b ∈ K, a * b ≠ b * a) ∧ ∃ x, conjSub (s x) K ≠ K := by
  obtain ⟨T, _, hT, e, he⟩ := h
  have hL : ∀ y z, tlab s e y z = y * z⁻¹ * y := by
    intro y z
    rw [tlab_apply]
    have := he (e.symm y) (e.symm z)
    simp only [Equiv.apply_symm_apply] at this
    exact this
  obtain ⟨K, hK, ⟨a, ha, b, hb, hab⟩, y, hy⟩ := core_facts hT (tlab s e) hL
  set φ := e.permCongrHom.symm
  refine ⟨K.map φ.toMonoidHom, ?_, ⟨φ a, ⟨a, ha, rfl⟩, φ b, ⟨b, hb, rfl⟩, ?_⟩, e.symm y, ?_⟩
  · rw [dis_eq_map s e]; exact isMinNormal_map φ hK
  · intro h; apply hab; apply φ.injective; rw [map_mul, map_mul]; exact h
  · intro h
    apply hy
    have h2 : conjSub (s (e.symm y)) (K.map φ.toMonoidHom) =
        (conjSub (tlab s e y) K).map φ.toMonoidHom := by
      rw [conjSub_map]
      congr 1
      rw [← tlab_symm s e (e.symm y), Equiv.apply_symm_apply]
    rw [h2] at h
    have := congrArg (fun L => L.map φ.symm.toMonoidHom) h
    simp only [map_symm_map] at this
    exact this

/-! ### Class forms -/

lemma class_X {T : Type} [Group T] {a : MulAut T} {k : ℕ}
    (h : IsClassForm (fun x y => s x y) T a k) :
    (∀ K, IsMinNormal K (displacementGroup s) → ∃ ψ : T ≃* K, ∀ x, ∃ t : T, ∀ g : T,
      s x * (ψ g : Equiv.Perm X) * (s x)⁻¹ =
        ψ ((MulAut.conj t * a * (MulAut.conj t)⁻¹) g)) ∧
    (∃ K, IsMinNormal K (displacementGroup s)) ∧
    {K | IsMinNormal K (displacementGroup s)}.ncard = k := by
  classical
  obtain ⟨hT, ha1, ha2, hk, e, he⟩ := h
  have haa : ∀ x, a (a x) = x := fun x => by
    have := congrArg (fun m : MulAut T => m x) ha2
    simpa [MulAut.mul_apply] using this
  set L := tlab s e
  have hL : ∀ (y z : Fin k → T ⧸ fixedSubgroup a) (t u : Fin k → T),
      (∀ i, y i = (t i : T ⧸ fixedSubgroup a)) → (∀ i, z i = (u i : T ⧸ fixedSubgroup a)) →
      ∀ i, L y z i = ((t i * a ((t i)⁻¹ * u i) : T) : T ⧸ fixedSubgroup a) := by
    intro y z t u hy hz i
    rw [tlab_apply]
    exact he (e.symm y) (e.symm z) t u (by simpa using hy) (by simpa using hz) i
  obtain ⟨hmin, hall, hinj⟩ := class_structure a L hL haa hT ha1
  set φ := e.permCongrHom.symm
  have hD : displacementGroup s = (displacementGroup L).map φ.toMonoidHom := dis_eq_map s e
  have hDs : (displacementGroup s).map φ.symm.toMonoidHom = displacementGroup L := by
    rw [hD, map_symm_map]
  have hchar : ∀ K, IsMinNormal K (displacementGroup s) ↔
      ∃ i, K = ((mu a i).range).map φ.toMonoidHom := by
    intro K
    constructor
    · intro hK
      have h1 := isMinNormal_map φ.symm hK
      rw [hDs] at h1
      obtain ⟨i, hi⟩ := hall _ h1
      refine ⟨i, ?_⟩
      rw [← hi]
      have := map_symm_map φ.symm K
      rw [MulEquiv.symm_symm] at this
      exact this.symm
    · rintro ⟨i, rfl⟩
      rw [hD]
      exact isMinNormal_map φ (hmin i)
  refine ⟨?_, ⟨_, (hchar _).mpr ⟨⟨0, hk⟩, rfl⟩⟩, ?_⟩
  · intro K hK
    obtain ⟨i, rfl⟩ := (hchar K).mp hK
    let ψ : T ≃* ((mu a i).range).map φ.toMonoidHom :=
      (MonoidHom.ofInjective (mu_inj a hT ha1 i)).trans (φ.subgroupMap (mu a i).range)
    have hψ : ∀ g, (ψ g : Equiv.Perm X) = φ (mu a i g) := fun g => rfl
    refine ⟨ψ, fun x => ⟨rep a (e x) i, fun g => ?_⟩⟩
    rw [hψ, hψ]
    have hsx : s x = φ (L (e x)) := (tlab_symm s e x).symm
    rw [hsx, ← map_mul, ← map_inv, ← map_mul, conj_mu a L hL haa (e x) i g]
    congr 2
    simp only [MulAut.mul_apply, MulAut.conj_apply, MulAut.conj_inv_apply, map_mul, map_inv]
    group
  · have hset : {K | IsMinNormal K (displacementGroup s)} =
        Set.range (fun i : Fin k => ((mu a i).range).map φ.toMonoidHom) := by
      ext K
      simp only [Set.mem_ofPred_eq, Set.mem_range]
      rw [hchar]
      exact ⟨fun ⟨i, hi⟩ => ⟨i, hi.symm⟩, fun ⟨i, hi⟩ => ⟨i, hi.symm⟩⟩
    rw [hset, Set.ncard_range_of_injective, Nat.card_eq_fintype_card, Fintype.card_fin]
    intro i j hij
    apply hinj
    simp only at hij ⊢
    have := congrArg (fun L => L.map φ.symm.toMonoidHom) hij
    rwa [map_symm_map, map_symm_map] at this

end RSGPaper.CoarseFinal

open RSGPaper RSGPaper.PrimH RSGPaper.CoarseNA RSGPaper.CoarseClass RSGPaper.CoarseClassPair
  RSGPaper.CoarseCore RSGPaper.CoarseFinal MinNormal in
theorem solution {V : Type} [Finite V] (G : SimpleGraph V) (hconn : G.Connected)
    (hedge : G.edgeSet.Nonempty) (σ : Index G → GraphAut G) (hσ : IsPrimitiveSystem G σ) :
    (FormAffine (vertexOp σ) ∨ FormCore (vertexOp σ) ∨
      ∃ (T : Type) (_ : Group T) (a : MulAut T) (k : ℕ), IsClassForm (vertexOp σ) T a k ∧
        (2 ≤ k → HasTrivialPairStabilizer T a)) ∧
    ¬ (FormAffine (vertexOp σ) ∧ FormCore (vertexOp σ)) ∧
    ¬ (FormAffine (vertexOp σ) ∧ FormClass (vertexOp σ)) ∧
    ¬ (FormCore (vertexOp σ) ∧ FormClass (vertexOp σ)) ∧
    ∀ (T : Type) [Group T] (a : MulAut T) (k : ℕ) (T' : Type) [Group T'] (a' : MulAut T')
      (k' : ℕ), IsClassForm (vertexOp σ) T a k → IsClassForm (vertexOp σ) T' a' k' →
        k = k' ∧ ∃ (φ : T ≃* T') (β : MulAut T'),
          a' = β * (φ.symm.trans (a.trans φ)) * β⁻¹ := by
  classical
  obtain ⟨o⟩ := hconn.nonempty
  set s := vertexLabel σ with hsdef
  -- (a) the trichotomy
  have partA : FormAffine (vertexOp σ) ∨ FormCore (vertexOp σ) ∨
      ∃ (T : Type) (_ : Group T) (a : MulAut T) (k : ℕ), IsClassForm (vertexOp σ) T a k ∧
        (2 ≤ k → HasTrivialPairStabilizer T a) := by
    by_cases hab : ∀ a ∈ displacementGroup (vertexLabel σ),
        ∀ b ∈ displacementGroup (vertexLabel σ), a * b = b * a
    · exact Or.inl (RSGPaper.CoarseA.affine_case hσ hconn hedge hab)
    · push Not at hab
      have hN := (thm_6_1_socle G hconn hedge σ hσ).1
      obtain ⟨𝒮, hfac, hcommAB, hind, hsup, hinv, htrans, -⟩ :=
        MinNormal.nonabelian_case (M := displacementGroup (vertexLabel σ))
          (H := witnessGroup G IndexKind.full σ) hN hab
      have hne : 𝒮.Nonempty := by
        by_contra h
        rw [Finset.not_nonempty_iff_eq_empty] at h
        apply displacement_ne_bot hσ.1 hedge
        rw [← hsup, h]
        simp
      obtain ⟨A0, hA0⟩ := hne
      rcases fix_dichotomy 𝒮 hσ hedge o (fun A hA => (hfac A hA).1) hinv htrans with hfix | hnofix
      · exact Or.inr (Or.inr ⟨A0, inferInstance, _, 𝒮.card,
          class_form hσ hedge o 𝒮 hfac hcommAB hind hsup hinv htrans hfix A0 hA0,
          fun hk => class_pair_stab hσ hedge o 𝒮 hfac hcommAB hind hsup hinv htrans hfix A0 hA0 hk⟩)
      · exact Or.inr (Or.inl
          (core_form hσ hedge o 𝒮 hfac hcommAB hind hsup hinv htrans hnofix A0 hA0))
  have hop : vertexOp σ = fun x y => s x y := rfl
  rw [hop] at partA ⊢
  refine ⟨partA, ?_, ?_, ?_, ?_⟩
  · -- affine vs core
    rintro ⟨hA, hC⟩
    obtain ⟨K, hK, ⟨a, ha, b, hb, hab⟩, -⟩ := core_X s hC
    exact hab (dis_comm_of_affine s hA a (hK.1 ha) b (hK.1 hb))
  · -- affine vs class
    rintro ⟨hA, ⟨T, _, a, k, hcl⟩⟩
    obtain ⟨hψ, ⟨K, hK⟩, -⟩ := class_X s hcl
    obtain ⟨ψ, -⟩ := hψ K hK
    obtain ⟨-, -, x, y, hxy⟩ := hcl.1
    apply hxy
    apply ψ.injective
    apply Subtype.ext
    rw [map_mul, map_mul, Subgroup.coe_mul, Subgroup.coe_mul]
    exact dis_comm_of_affine s hA _ (hK.1 (ψ x).property) _ (hK.1 (ψ y).property)
  · -- core vs class
    rintro ⟨hC, ⟨T, _, a, k, hcl⟩⟩
    obtain ⟨K, hK, -, x, hx⟩ := core_X s hC
    obtain ⟨hψ, -, -⟩ := class_X s hcl
    obtain ⟨ψ, hconj⟩ := hψ K hK
    obtain ⟨t, ht⟩ := hconj x
    apply hx
    have hle : conjSub (s x) K ≤ K := by
      rintro _ ⟨y, hy, rfl⟩
      obtain ⟨g, hg⟩ := ψ.surjective ⟨y, hy⟩
      have hyg : y = (ψ g : Equiv.Perm V) := by rw [hg]
      show s x * y * (s x)⁻¹ ∈ K
      rw [hyg, ht g]
      exact (ψ _).property
    apply Subgroup.eq_of_le_of_card_ge hle
    rw [conjSub, Subgroup.card_map_of_injective (MulAut.conj (s x)).injective]
  · -- uniqueness of the class data
    intro T _ a k T' _ a' k' h1 h2
    obtain ⟨hψ1, ⟨K, hK⟩, hn1⟩ := class_X s h1
    obtain ⟨hψ2, -, hn2⟩ := class_X s h2
    refine ⟨hn1.symm.trans hn2, ?_⟩
    obtain ⟨ψ, hc1⟩ := hψ1 K hK
    obtain ⟨ψ', hc2⟩ := hψ2 K hK
    obtain ⟨t, ht⟩ := hc1 o
    obtain ⟨t', ht'⟩ := hc2 o
    let φ0 : T ≃* T' := ψ.trans ψ'.symm
    have key : ∀ g, φ0 ((MulAut.conj t * a * (MulAut.conj t)⁻¹) g) =
        (MulAut.conj t' * a' * (MulAut.conj t')⁻¹) (φ0 g) := by
      intro g
      apply ψ'.injective
      apply Subtype.ext
      have e1 : (ψ' (φ0 ((MulAut.conj t * a * (MulAut.conj t)⁻¹) g)) : Equiv.Perm V) =
          (ψ ((MulAut.conj t * a * (MulAut.conj t)⁻¹) g) : Equiv.Perm V) := by
        simp [φ0]
      have e2 : (ψ g : Equiv.Perm V) = (ψ' (φ0 g) : Equiv.Perm V) := by simp [φ0]
      rw [e1, ← ht g, e2, ht' (φ0 g)]
    let φ : T ≃* T' := (MulAut.conj t).trans φ0
    refine ⟨φ, (MulAut.conj t')⁻¹, ?_⟩
    ext x'
    show a' x' = ((MulAut.conj t')⁻¹ * (φ.symm.trans (a.trans φ)) * (MulAut.conj t')⁻¹⁻¹) x'
    rw [inv_inv, MulAut.mul_apply, MulAut.mul_apply]
    set y := (MulAut.conj t') x'
    have hφ : ∀ z, φ z = φ0 ((MulAut.conj t) z) := fun _ => rfl
    have hφs : ∀ w, φ.symm w = (MulAut.conj t)⁻¹ (φ0.symm w) := fun _ => rfl
    show a' x' = (MulAut.conj t')⁻¹ (φ (a (φ.symm y)))
    rw [hφs, hφ]
    have hb : (MulAut.conj t) (a ((MulAut.conj t)⁻¹ (φ0.symm y))) =
        (MulAut.conj t * a * (MulAut.conj t)⁻¹) (φ0.symm y) := rfl
    rw [hb, key, MulEquiv.apply_symm_apply]
    simp only [MulAut.mul_apply, y]
    rw [show (MulAut.conj t')⁻¹ ((MulAut.conj t') (a' ((MulAut.conj t')⁻¹ ((MulAut.conj t') x')))) =
        a' x' by simp; group]
