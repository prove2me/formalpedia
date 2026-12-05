-- Prove2me | solution 1 for GlobalTheory.AvgRestr.avg_pi_comp
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-05T15:22:42.62711+00:00
-- url     : https://prove2.me/submissions/f0a39602-d7ac-4c61-bd65-5ad8b1986cb5

import Mathlib
import Definitions.hex_1c.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_T2SpaceFiniteAdeleRing
import Definitions.hex_da.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwOrbEqFinsumTwTerm
import Definitions.hex_5c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgEqOfLeRightStabiliser
import Definitions.hex_6a.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubgroupAverageLinearTranslateConst
import Definitions.hex_4f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupAverageRestrictedProductMaxCompactProd
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.AvgRestr
theorem avgpc_comp_surj {A B : Type} [Group A] [Group B] (π : A →* B) (hπ : Function.Surjective π) (v : B → ℂ) :
    avg (v ∘ π) = avg v := by
  have hst : rStab (v ∘ π) = (rStab v).comap π := by
    ext a
    show (∀ x, v (π (x * a)) = v (π x)) ↔ ∀ y, v (y * π a) = v y
    constructor
    · intro h y
      obtain ⟨x, rfl⟩ := hπ y
      rw [← _root_.map_mul]; exact h x
    · intro h x
      rw [_root_.map_mul]; exact h (π x)
  have hmem : ∀ a, a ∈ rStab (v ∘ π) ↔ π a ∈ rStab v := fun a => by rw [hst, Subgroup.mem_comap]
  have hout : ∀ (b : B), v ((b : B ⧸ rStab v).out) = v b := by
    intro b
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (rStab v) b
    rw [hk]; exact k.2 b
  have hidx : (rStab (v ∘ π)).index = (rStab v).index := by
    rw [hst]; exact Subgroup.index_comap_of_surjective _ hπ
  let f : A ⧸ rStab (v ∘ π) → B ⧸ rStab v := fun q => (π q.out : B ⧸ rStab v)
  have hf : Function.Bijective f := by
    constructor
    · intro q1 q2 h
      have h' := QuotientGroup.eq.1 h
      rw [← _root_.map_inv, ← _root_.map_mul, ← hmem] at h'
      rw [← QuotientGroup.out_eq' q1, ← QuotientGroup.out_eq' q2]
      exact QuotientGroup.eq.2 h'
    · intro y
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
      obtain ⟨a, rfl⟩ := hπ b
      refine ⟨(a : A ⧸ rStab (v ∘ π)), ?_⟩
      show ((π (a : A ⧸ rStab (v ∘ π)).out : B) : B ⧸ rStab v) = (π a : B ⧸ rStab v)
      apply QuotientGroup.eq.2
      rw [← _root_.map_inv, ← _root_.map_mul, ← hmem]
      exact QuotientGroup.eq.1 (QuotientGroup.out_eq' (a : A ⧸ rStab (v ∘ π)))
  let e := Equiv.ofBijective f hf
  unfold avg
  rw [hidx]
  congr 1
  rw [← finsum_comp_equiv e]
  apply finsum_congr
  intro q
  show v (π q.out) = v ((π q.out : B ⧸ rStab v).out)
  rw [hout]

theorem avgpc_eq_of_le {H : Type} [Group H] (u : H → ℂ) (L : Subgroup H) (hL : L ≤ rStab u)
    (hfin : L.index ≠ 0) :
    avg u = (L.index : ℂ)⁻¹ * ∑ᶠ q : H ⧸ L, u q.out := by
  have hout : ∀ (b : H), u ((b : H ⧸ rStab u).out) = u b := by
    intro b
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (rStab u) b
    rw [hk]; exact k.2 b
  have hLi : L.FiniteIndex := ⟨hfin⟩
  have hKi : (rStab u).FiniteIndex := ⟨fun h => hfin (Nat.eq_zero_of_zero_dvd (h ▸ Subgroup.index_dvd_of_le hL))⟩
  have hrel := Subgroup.relIndex_mul_index hL
  letI : Fintype (H ⧸ L) := Fintype.ofFinite _
  letI : Fintype (H ⧸ rStab u) := Fintype.ofFinite _
  have hKfin : (L.subgroupOf (rStab u)).FiniteIndex := ⟨by
    intro h; have : L.relIndex (rStab u) = 0 := h
    rw [this, Nat.zero_mul] at hrel; exact hfin hrel.symm⟩
  letI : Fintype ((rStab u) ⧸ L.subgroupOf (rStab u)) := Fintype.ofFinite _
  let e := Subgroup.quotientEquivProdOfLE hL
  have h1 : ∀ q : H ⧸ L, u q.out = u ((e q).1).out := by
    intro q
    have : (e q).1 = ((q.out : H) : H ⧸ rStab u) := by
      conv_lhs => rw [← QuotientGroup.out_eq' q]
      rfl
    rw [this, hout]
  rw [finsum_congr h1, ← finsum_comp_equiv e.symm]
  simp only [Equiv.apply_symm_apply]
  rw [finsum_eq_sum_of_fintype, Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← Finset.mul_sum, avg, finsum_eq_sum_of_fintype, ← hrel]
  have hc : Fintype.card ((rStab u) ⧸ L.subgroupOf (rStab u)) = L.relIndex (rStab u) := by
    rw [Subgroup.relIndex, Subgroup.index, Nat.card_eq_fintype_card]
  rw [hc]
  have h0 : (L.relIndex (rStab u) : ℂ) ≠ 0 := by
    have : L.relIndex (rStab u) ≠ 0 := fun h => by rw [h, Nat.zero_mul] at hrel; exact hfin hrel.symm
    exact_mod_cast this
  push_cast
  rw [_root_.mul_inv, show ∀ (r a s : ℂ), r⁻¹ * a⁻¹ * (r * s) = (r⁻¹ * r) * (a⁻¹ * s) from fun r a s => by ring,
    _root_.inv_mul_cancel₀ h0, _root_.one_mul]

theorem avgpc_pi {J : Type} [Fintype J] (M : J → Type) [∀ j, Group (M j)] (v : ∀ j, M j → ℂ)
    (hv : ∀ j, (rStab (v j)).index ≠ 0) :
    avg (fun x : (∀ j, M j) => ∏ j, v j (x j)) = ∏ j, avg (v j) := by
  set F : (∀ j, M j) → ℂ := fun x => ∏ j, v j (x j) with hF
  set L : Subgroup (∀ j, M j) := Subgroup.pi Set.univ (fun j => rStab (v j)) with hLdef
  have hL : L ≤ rStab F := by
    intro k hk x
    show ∏ j, v j ((x * k) j) = ∏ j, v j (x j)
    refine Finset.prod_congr rfl fun j _ => ?_
    exact ((Subgroup.mem_pi Set.univ).mp hk j (Set.mem_univ j)) (x j)
  let Φ : (∀ j, M j) ⧸ L → ∀ j, M j ⧸ rStab (v j) := fun q j => ((q.out j : M j) : M j ⧸ rStab (v j))
  have hΦ : Function.Bijective Φ := by
    constructor
    · intro q1 q2 h
      rw [← QuotientGroup.out_eq' q1, ← QuotientGroup.out_eq' q2]
      apply QuotientGroup.eq.2
      refine (Subgroup.mem_pi Set.univ).mpr fun j _ => ?_
      exact QuotientGroup.eq.1 (congrFun h j)
    · intro r
      refine ⟨((fun j => (r j).out : ∀ j, M j) : (∀ j, M j) ⧸ L), ?_⟩
      funext j
      obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul L (fun j => (r j).out)
      show ((((fun j => (r j).out : ∀ j, M j) : (∀ j, M j) ⧸ L).out j : M j) : M j ⧸ rStab (v j)) = r j
      rw [hl, Pi.mul_apply, QuotientGroup.mk_mul_of_mem _ ((Subgroup.mem_pi Set.univ).mp l.2 j (Set.mem_univ j)),
        QuotientGroup.out_eq']
  have hidx : L.index = ∏ j, (rStab (v j)).index := by
    rw [Subgroup.index, Nat.card_congr (Equiv.ofBijective Φ hΦ), Nat.card_pi]
    rfl
  have hfin : L.index ≠ 0 := by rw [hidx]; exact Finset.prod_ne_zero_iff.mpr fun j _ => hv j
  have hLi : L.FiniteIndex := ⟨hfin⟩
  have hKi : ∀ j, (rStab (v j)).FiniteIndex := fun j => ⟨hv j⟩
  letI : Fintype ((∀ j, M j) ⧸ L) := Fintype.ofFinite _
  letI : ∀ j, Fintype (M j ⧸ rStab (v j)) := fun j => Fintype.ofFinite _
  have hout : ∀ j (b : M j), v j ((b : M j ⧸ rStab (v j)).out) = v j b := by
    intro j b
    obtain ⟨k, hk⟩ := QuotientGroup.mk_out_eq_mul (rStab (v j)) b
    rw [hk]; exact k.2 b
  rw [avgpc_eq_of_le F L hL hfin]
  simp only [avg]
  rw [Finset.prod_mul_distrib, Finset.prod_inv_distrib, hidx, Nat.cast_prod]
  congr 1
  have h2 : ∀ q : (∀ j, M j) ⧸ L, F q.out = ∏ j, v j ((Φ q j).out) := by
    intro q; simp only [hF, Φ, hout]
  have hce := finsum_comp_equiv (Equiv.ofBijective Φ hΦ) (f := fun r => ∏ j, v j ((r j).out))
  simp only [Equiv.ofBijective_apply] at hce
  rw [finsum_congr h2, hce]
  rw [finsum_eq_sum_of_fintype]
  simp only [finsum_eq_sum_of_fintype]
  rw [Finset.prod_univ_sum]
  simp

theorem solution {H : Type} [Group H] {ι : Type} [Fintype ι] {G : ι → Type} [∀ i, Group (G i)]
    (π : H →* ∀ i, G i) (hπ : Function.Surjective π) (u : ∀ i, G i → ℂ) (hu : ∀ i, (rStab (u i)).index ≠ 0) :
    avg (fun k => ∏ i, u i (π k i)) = ∏ i, avg (u i) := by
  have h := avgpc_comp_surj π hπ (fun x : (∀ i, G i) => ∏ i, u i (x i))
  rw [avgpc_pi G u hu] at h
  exact h
