-- Prove2me | solution 1 for BBAbelianDecomp.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T15:49:00.668429+00:00
-- url     : https://prove2.me/submissions/7a3b8279-33e8-44d2-bf9f-327fd1379ebf

import Mathlib
import Definitions.hex_30.hex_d1.Def_BBAbelianDecomp_Extension

open BBAbelianDecomp

namespace P2M_df7e4e4f

open BBAbelianDecomp.ExtSetup

variable {G : Type*} [AddCommGroup G] (S : ExtSetup G)

lemma sum_smul_sum_smul {ι κ A : Type*} [Fintype ι] [Fintype κ] [AddCommGroup A]
    (z : ι → ℤ) (c : ι → κ → ℤ) (X : κ → A) :
    ∑ j, z j • ∑ i, c j i • X i = ∑ i, (∑ j, z j * c j i) • X i := by
  simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
  exact Finset.sum_comm

lemma phi_apply (t : S.Idx → ℤ) :
    S.Phi t = ∑ j, t (Sum.inl j) • S.h j + ∑ l, t (Sum.inr l) • S.w l := by
  show ∑ k, t k • S.evalSeq k = _
  rw [Fintype.sum_sum_type]
  rfl

lemma pairT_apply (v : S.Idx → UnitAddCircle) (t : S.Idx → ℤ) :
    pairT v t = ∑ j, t (Sum.inl j) • v (Sum.inl j) + ∑ l, t (Sum.inr l) • v (Sum.inr l) := by
  unfold pairT
  rw [Fintype.sum_sum_type]

lemma sum_smul_h (z : Fin S.d → ℤ) :
    ∑ j, z j • S.h j = ∑ j, z j • S.a j + ∑ l, (∑ j, z j * S.β j l) • S.w l := by
  unfold ExtSetup.h
  simp only [smul_add, Finset.sum_add_distrib, sum_smul_sum_smul]

lemma sum_smul_a (z : Fin S.d → ℤ) :
    ∑ j, z j • S.a j = ∑ i, (∑ j, z j * S.α j i) • S.y' i := by
  unfold ExtSetup.a
  exact sum_smul_sum_smul z S.α S.y'

lemma phaseCyc_eq {r : ℕ} (N : Fin r → ℕ) [∀ i, NeZero (N i)] (η x : (i : Fin r) → ZMod (N i)) :
    phaseCyc N η x = ∑ i, ZMod.toAddCircle (η i * x i) := by
  unfold phaseCyc
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [← ZMod.toAddCircle_natCast]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

lemma phaseCyc_zero_right {r : ℕ} (N : Fin r → ℕ) (η : (i : Fin r) → ZMod (N i)) :
    phaseCyc N η 0 = 0 := by
  unfold phaseCyc
  simp

lemma toAddCircle_intCast_mul {M : ℕ} [NeZero M] (k : ℤ) (ξ : ZMod M) :
    ZMod.toAddCircle ((k : ZMod M) * ξ) = k • ZMod.toAddCircle ξ := by
  rw [← zsmul_eq_mul, map_zsmul]

lemma toAddCircle_mul_intCast {M : ℕ} [NeZero M] (k : ℤ) (ξ : ZMod M) :
    ZMod.toAddCircle (ξ * (k : ZMod M)) = k • ZMod.toAddCircle ξ := by
  rw [mul_comm, toAddCircle_intCast_mul]

lemma toAddCircle_mul_natCast {M : ℕ} [NeZero M] (k : ℕ) (ξ : ZMod M) :
    ZMod.toAddCircle (ξ * (k : ZMod M)) = k • ZMod.toAddCircle ξ := by
  rw [mul_comm, ← nsmul_eq_mul, map_nsmul]

/-- the right-hand side of the congruence system -/
def Tv (v : S.Idx → UnitAddCircle) (j : Fin S.d) : UnitAddCircle :=
  v (Sum.inl j) - ∑ l, S.β j l • v (Sum.inr l)

lemma cong_iff [∀ i, NeZero (S.M i)] (v : S.Idx → UnitAddCircle) (ξ : S.CycPlus) :
    S.Cong v ξ ↔ ∀ j, ∑ i, S.α j i • ZMod.toAddCircle (ξ i) = Tv S v j := by
  unfold Cong Tv
  have : ∀ j i, ((((S.α j i * ((ξ i).val : ℤ) : ℤ) : ℝ) / (S.M i : ℝ) : ℝ) : UnitAddCircle) =
      S.α j i • ZMod.toAddCircle (ξ i) := by
    intro j i
    rw [← ZMod.toAddCircle_intCast, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
      toAddCircle_intCast_mul]
  simp only [this]

lemma phaseF_eq [∀ i, NeZero (S.N i)] [∀ i, NeZero (S.M i)] [NeZero S.Δ] (a f : S.Fco) :
    S.phaseF a f = ∑ i, ZMod.toAddCircle (a.1 i * f.1 i) +
      ∑ i, ZMod.toAddCircle (a.2.1 i * f.2.1 i) +
      ∑ l, ZMod.toAddCircle (a.2.2 l * f.2.2 l) := by
  unfold phaseF
  rw [phaseCyc_eq, phaseCyc_eq]
  congr 1
  refine Finset.sum_congr rfl (fun l _ => ?_)
  rw [← ZMod.toAddCircle_natCast]
  congr 1
  push_cast
  rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]

lemma val_intCast_smul {n : ℕ} [NeZero n] {g : G} (hg : n • g = 0) (k : ℤ) :
    ((k : ZMod n).val) • g = k • g := by
  have h1 : (((k : ZMod n).val : ℕ) : ℤ) = k % n := ZMod.val_intCast k
  rw [← natCast_zsmul, h1]
  conv_rhs => rw [← Int.emod_add_mul_ediv k n]
  rw [add_zsmul]
  have : ((n : ℤ) * (k / n)) • g = 0 := by
    rw [mul_comm, mul_zsmul, natCast_zsmul, hg, zsmul_zero]
  rw [this, add_zero]

lemma exists_toAddCircle_eq {n : ℕ} [NeZero n] {q : UnitAddCircle} (hq : n • q = 0) :
    ∃ u : ZMod n, ZMod.toAddCircle u = q := by
  obtain ⟨m, -, hm⟩ := (AddCircle.nsmul_eq_zero_iff (NeZero.pos n)).1 hq
  refine ⟨(m : ZMod n), ?_⟩
  rw [ZMod.toAddCircle_natCast, ← hm, mul_one]

lemma delta_ne_zero [Finite G] : S.Δ ≠ 0 := by
  unfold Δ L relLattice
  exact AddSubgroup.FiniteIndex.index_ne_zero

lemma delta_smul_phi (t : S.Idx → ℤ) : S.Δ • S.Phi t = 0 := by
  have h := AddSubgroup.nsmul_index_mem S.L t
  have h2 : S.Phi (S.Δ • t) = 0 := h
  rw [map_nsmul] at h2
  exact h2

lemma delta_smul_w (l : Fin S.b) : S.Δ • S.w l = 0 := by
  classical
  have := delta_smul_phi S (Pi.single (Sum.inr l) 1)
  rw [phi_apply] at this
  simpa [Pi.single_apply] using this

lemma M_smul_y' (hS : S.Valid) (i : Fin S.s) : S.M i • S.y' i = 0 := by
  rw [← (hS.2.1 i).2]
  exact addOrderOf_nsmul_eq_zero _

lemma indep (hS : S.Valid) [∀ i, NeZero (S.M i)] (z : Fin S.s → ℤ)
    (hz : ∑ i, z i • S.y' i = 0) (i : Fin S.s) : ((z i : ℤ) : ZMod (S.M i)) = 0 := by
  have hinj := hS.2.2
  let p : ((i : Fin S.r) → Fin (S.N i)) × ((i : Fin S.s) → Fin (S.M i)) :=
    (fun i => ⟨0, by have := (hS.1 i).1; omega⟩,
      fun i => ⟨((z i : ℤ) : ZMod (S.M i)).val, ZMod.val_lt _⟩)
  let p' : ((i : Fin S.r) → Fin (S.N i)) × ((i : Fin S.s) → Fin (S.M i)) :=
    (fun i => ⟨0, by have := (hS.1 i).1; omega⟩, fun i => ⟨0, by have := (hS.2.1 i).1; omega⟩)
  have heq : p = p' := by
    apply hinj
    simp only [p, p', zero_smul, Finset.sum_const_zero, zero_add]
    rw [← hz]
    exact Finset.sum_congr rfl (fun i _ => val_intCast_smul (M_smul_y' S hS i) (z i))
  have := congrArg (fun q => ((q.2 i : Fin (S.M i)) : ℕ)) heq
  simp only [p, p'] at this
  exact (ZMod.val_eq_zero _).1 this

lemma gen (hA : S.Asub = S.Hplus) (k : Fin S.s) :
    ∃ cc : Fin S.d → ℤ, ∑ j, cc j • S.a j = S.y' k := by
  have hk : S.y' k ∈ AddSubgroup.closure (Set.range S.a) := by
    have : S.y' k ∈ S.Hplus := AddSubgroup.subset_closure (Set.mem_range_self k)
    rw [← hA] at this
    exact this
  obtain ⟨cc, hcc⟩ := AddSubgroup.mem_closure_range_iff_of_fintype.1 hk
  exact ⟨cc, hcc.symm⟩

lemma cons {c : S.Cyc × (S.Idx → UnitAddCircle)} (hc : c ∈ S.Pperp) (z : Fin S.d → ℤ)
    (hz : ∑ j, z j • S.a j = 0) : ∑ j, z j • Tv S c.2 j = 0 := by
  let t : S.Idx → ℤ := Sum.elim z (fun l => -∑ j, z j * S.β j l)
  have hP : ((0 : S.Cyc), t) ∈ S.P := by
    show S.Psi 0 t = 0
    unfold Psi
    rw [phi_apply]
    simp only [t, Sum.elim_inl, Sum.elim_inr]
    rw [sum_smul_h, hz]
    simp [neg_smul, Finset.sum_neg_distrib]
  have h := hc _ hP
  dsimp only at h
  rw [phaseCyc_zero_right, pairT_apply, zero_add] at h
  simp only [t, Sum.elim_inl, Sum.elim_inr, neg_smul, Finset.sum_neg_distrib] at h
  rw [← h]
  unfold Tv
  simp only [smul_sub, Finset.sum_sub_distrib, sum_smul_sum_smul]
  rw [sub_eq_add_neg]

lemma cong_unique (hS : S.Valid) (hA : S.Asub = S.Hplus) [∀ i, NeZero (S.M i)]
    (v : S.Idx → UnitAddCircle) (ξ ξ' : S.CycPlus) (h : S.Cong v ξ) (h' : S.Cong v ξ') :
    ξ = ξ' := by
  rw [cong_iff] at h h'
  choose cc hcc using gen S hA
  funext k
  have hδ : ∀ j, ∑ i, S.α j i • ZMod.toAddCircle ((ξ - ξ') i) = 0 := by
    intro j
    simp only [Pi.sub_apply, map_sub, smul_sub, Finset.sum_sub_distrib, h j, h' j, sub_self]
  have hrel : ∀ i, ((∑ j, cc k j * S.α j i : ℤ) : ZMod (S.M i)) = if i = k then 1 else 0 := by
    intro i
    have h0 : ∑ i, ((∑ j, cc k j * S.α j i) - (if i = k then 1 else 0)) • S.y' i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← sum_smul_a, hcc k, ite_smul, one_smul,
        zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_self]
    have := indep S hS _ h0 i
    rw [Int.cast_sub, sub_eq_zero] at this
    rw [this]
    split_ifs <;> simp
  have key : ZMod.toAddCircle ((ξ - ξ') k) = 0 := by
    have e1 : ZMod.toAddCircle ((ξ - ξ') k) =
        ∑ i, ZMod.toAddCircle (((∑ j, cc k j * S.α j i : ℤ) : ZMod (S.M i)) * (ξ - ξ') i) := by
      simp only [hrel, ite_mul, one_mul, zero_mul, apply_ite, map_zero, Finset.sum_ite_eq',
        Finset.mem_univ, if_true]
    rw [e1]
    simp only [toAddCircle_intCast_mul]
    rw [← sum_smul_sum_smul]
    simp only [hδ, smul_zero, Finset.sum_const_zero]
  have := (ZMod.toAddCircle_eq_zero).1 key
  exact sub_eq_zero.1 this

lemma cong_exists (hS : S.Valid) (hA : S.Asub = S.Hplus) [∀ i, NeZero (S.M i)]
    {c : S.Cyc × (S.Idx → UnitAddCircle)} (hc : c ∈ S.Pperp) :
    ∃ ξ : S.CycPlus, S.Cong c.2 ξ := by
  choose cc hcc using gen S hA
  have htors : ∀ k, S.M k • (∑ j, cc k j • Tv S c.2 j) = 0 := by
    intro k
    have h := cons S hc (fun j => (S.M k : ℤ) * cc k j) (by
      simp only [mul_smul, ← Finset.smul_sum, hcc k, natCast_zsmul, M_smul_y' S hS k])
    rw [← h, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [mul_smul, natCast_zsmul]
  have hξ : ∀ k, ∃ u : ZMod (S.M k), ZMod.toAddCircle u = ∑ j, cc k j • Tv S c.2 j :=
    fun k => exists_toAddCircle_eq (htors k)
  choose ξ hξ using hξ
  refine ⟨ξ, ?_⟩
  rw [cong_iff]
  intro j0
  simp only [hξ]
  have h := cons S hc (fun j => (∑ i, S.α j0 i * cc i j) - if j = j0 then 1 else 0) (by
    simp only [sub_smul, Finset.sum_sub_distrib, Finset.sum_smul, ite_smul, one_smul,
      zero_smul, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Finset.sum_comm]
    simp only [mul_smul, ← Finset.smul_sum, hcc]
    unfold ExtSetup.a
    exact sub_self _)
  simp only [sub_smul, Finset.sum_sub_distrib, ite_smul, one_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, sub_eq_zero] at h
  rw [← h, sum_smul_sum_smul]

lemma xiSol_eq (hS : S.Valid) (hA : S.Asub = S.Hplus) [∀ i, NeZero (S.M i)]
    {v : S.Idx → UnitAddCircle} {ξ : S.CycPlus} (h : S.Cong v ξ) : S.xiSol v = ξ := by
  have hex : ∃ ξ, S.Cong v ξ := ⟨ξ, h⟩
  rw [xiSol, dif_pos hex]
  exact cong_unique S hS hA v _ _ hex.choose_spec h

lemma labelDelta_eq [NeZero S.Δ] {q : UnitAddCircle} {u : ZMod S.Δ}
    (hu : ZMod.toAddCircle u = q) : S.labelDelta q = u := by
  have hex : ∃ u : ZMod S.Δ, ((((u.val : ℝ) / (S.Δ : ℝ)) : ℝ) : UnitAddCircle) = q :=
    ⟨u, by rw [← ZMod.toAddCircle_apply]; exact hu⟩
  rw [labelDelta, dif_pos hex]
  have h1 := hex.choose_spec
  rw [← ZMod.toAddCircle_apply] at h1
  exact ZMod.toAddCircle_injective _ (h1.trans hu.symm)

lemma toAddCircle_labelDelta [NeZero S.Δ] {q : UnitAddCircle} (hq : S.Δ • q = 0) :
    ZMod.toAddCircle (S.labelDelta q) = q := by
  obtain ⟨u, hu⟩ := exists_toAddCircle_eq hq
  rw [labelDelta_eq S hu, hu]

lemma delta_smul_q {c : S.Cyc × (S.Idx → UnitAddCircle)} (hc : c ∈ S.Pperp) (l : Fin S.b) :
    S.Δ • c.2 (Sum.inr l) = 0 := by
  classical
  let t : S.Idx → ℤ := Pi.single (Sum.inr l) (S.Δ : ℤ)
  have hP : ((0 : S.Cyc), t) ∈ S.P := by
    show S.Psi 0 t = 0
    unfold Psi
    rw [phi_apply]
    simp [t, Pi.single_apply, natCast_zsmul, delta_smul_w]
  have h := hc _ hP
  dsimp only at h
  rw [phaseCyc_zero_right, pairT_apply, zero_add] at h
  simpa [t, Pi.single_apply, natCast_zsmul] using h

lemma tau_mem (hS : S.Valid) (hA : S.Asub = S.Hplus) [∀ i, NeZero (S.N i)]
    [∀ i, NeZero (S.M i)] [NeZero S.Δ]
    {c : S.Cyc × (S.Idx → UnitAddCircle)} (hc : c ∈ S.Pperp) : S.tau c ∈ S.KThetaPerp := by
  intro f hf
  have hf' : S.Theta f = 0 := hf
  obtain ⟨ξ, hξ⟩ := cong_exists S hS hA hc
  have hxi : S.xiSol c.2 = ξ := xiSol_eq S hS hA hξ
  have hlab : ∀ l, ZMod.toAddCircle (S.labelDelta (c.2 (Sum.inr l))) = c.2 (Sum.inr l) :=
    fun l => toAddCircle_labelDelta S (delta_smul_q S hc l)
  choose cc hcc using gen S hA
  let z : Fin S.d → ℤ := fun j => ∑ i, ((f.2.1 i).val : ℤ) * cc i j
  have hz : ∑ j, z j • S.a j = ∑ i, (f.2.1 i).val • S.y' i := by
    simp only [z, Finset.sum_smul, mul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.smul_sum, hcc, natCast_zsmul]
  have hrel : ∀ i, ((∑ j, z j * S.α j i : ℤ) : ZMod (S.M i)) = f.2.1 i := by
    intro i
    have h0 : ∑ i, ((∑ j, z j * S.α j i) - ((f.2.1 i).val : ℤ)) • S.y' i = 0 := by
      simp only [sub_smul, Finset.sum_sub_distrib, ← sum_smul_a, hz, natCast_zsmul, sub_self]
    have := indep S hS _ h0 i
    rw [Int.cast_sub, sub_eq_zero, Int.cast_natCast, ZMod.natCast_zmod_val] at this
    exact this
  let t : S.Idx → ℤ := Sum.elim z (fun l => ((f.2.2 l).val : ℤ) - ∑ j, z j * S.β j l)
  have hP : (f.1, t) ∈ S.P := by
    show S.Psi f.1 t = 0
    unfold Psi
    rw [phi_apply]
    simp only [t, Sum.elim_inl, Sum.elim_inr]
    rw [sum_smul_h, hz, ← hf']
    unfold Theta
    simp only [sub_smul, Finset.sum_sub_distrib, natCast_zsmul]
    abel
  have hPc := hc _ hP
  dsimp only at hPc
  show S.phaseF (S.tau c) f = 0
  rw [phaseF_eq]
  unfold tau
  dsimp only
  rw [hxi, ← hPc, phaseCyc_eq, pairT_apply, add_assoc]
  congr 1
  have e2 : ∑ i, ZMod.toAddCircle (ξ i * f.2.1 i) = ∑ j, z j • Tv S c.2 j := by
    rw [cong_iff] at hξ
    simp only [← hξ, sum_smul_sum_smul]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← hrel i, toAddCircle_mul_intCast]
  have e3 : ∑ l, ZMod.toAddCircle (S.labelDelta (c.2 (Sum.inr l)) * f.2.2 l) =
      ∑ l, (f.2.2 l).val • c.2 (Sum.inr l) := by
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [← ZMod.natCast_zmod_val (f.2.2 l), toAddCircle_mul_natCast, ZMod.natCast_zmod_val, hlab]
  rw [e2, e3]
  simp only [t, Sum.elim_inl, Sum.elim_inr]
  unfold Tv
  simp only [smul_sub, Finset.sum_sub_distrib, sub_smul, sum_smul_sum_smul, natCast_zsmul]
  abel

end P2M_df7e4e4f

open P2M_df7e4e4f in
theorem solution (G : Type*) [AddCommGroup G] [Finite G] (S : ExtSetup G) (hS : S.Valid)
    (hA : S.Asub = S.Hplus) :
    (∀ c ∈ S.Pperp, ∃! ξ : S.CycPlus, S.Cong c.2 ξ) ∧
      (∀ c ∈ S.Pperp, ∀ l, S.Δ • c.2 (Sum.inr l) = 0) ∧
      (∀ c ∈ S.Pperp, S.tau c ∈ S.KThetaPerp) ∧
      Set.BijOn S.tau S.Pperp S.KThetaPerp ∧
      (∀ c ∈ S.Pperp, ∀ c' ∈ S.Pperp, S.tau (c + c') = S.tau c + S.tau c') := by
  haveI : ∀ i, NeZero (S.N i) := fun i => ⟨by have := (hS.1 i).1; omega⟩
  haveI : ∀ i, NeZero (S.M i) := fun i => ⟨by have := (hS.2.1 i).1; omega⟩
  haveI : NeZero S.Δ := ⟨delta_ne_zero S⟩
  have hmaps : ∀ c ∈ S.Pperp, S.tau c ∈ S.KThetaPerp := fun c hc => tau_mem S hS hA hc
  refine ⟨?_, fun c hc l => delta_smul_q S hc l, hmaps, ⟨fun c hc => hmaps c hc, ?_, ?_⟩, ?_⟩
  · intro c hc
    obtain ⟨ξ, hξ⟩ := cong_exists S hS hA hc
    exact ⟨ξ, hξ, fun ξ' hξ' => cong_unique S hS hA _ _ _ hξ' hξ⟩
  · -- injectivity
    intro c hc c' hc' heq
    obtain ⟨ξ, hξ⟩ := cong_exists S hS hA hc
    obtain ⟨ξ', hξ'⟩ := cong_exists S hS hA hc'
    have e1 : c.1 = c'.1 := (congrArg Prod.fst heq : (S.tau c).1 = (S.tau c').1)
    have e2 : S.xiSol c.2 = S.xiSol c'.2 := congrArg (fun x => x.2.1) heq
    have e3 : ∀ l, S.labelDelta (c.2 (Sum.inr l)) = S.labelDelta (c'.2 (Sum.inr l)) :=
      fun l => congrFun (congrArg (fun x => x.2.2) heq) l
    rw [xiSol_eq S hS hA hξ, xiSol_eq S hS hA hξ'] at e2
    have hq : ∀ l, c.2 (Sum.inr l) = c'.2 (Sum.inr l) := by
      intro l
      rw [← toAddCircle_labelDelta S (delta_smul_q S hc l),
        ← toAddCircle_labelDelta S (delta_smul_q S hc' l), e3 l]
    have hp : ∀ j, c.2 (Sum.inl j) = c'.2 (Sum.inl j) := by
      intro j
      rw [cong_iff] at hξ hξ'
      have h1 := hξ j
      have h2 := hξ' j
      rw [e2] at h1
      unfold Tv at h1 h2
      simp only [hq] at h1
      exact (sub_left_inj).1 (h1.symm.trans h2)
    refine Prod.ext e1 (funext fun k => ?_)
    cases k with
    | inl j => exact hp j
    | inr l => exact hq l
  · -- surjectivity
    intro a ha
    let v : S.Idx → UnitAddCircle := Sum.elim
      (fun j => ∑ i, S.α j i • ZMod.toAddCircle (a.2.1 i) +
        ∑ l, S.β j l • ZMod.toAddCircle (a.2.2 l))
      (fun l => ZMod.toAddCircle (a.2.2 l))
    have hcong : S.Cong v a.2.1 := by
      rw [cong_iff]
      intro j
      unfold Tv
      simp only [v, Sum.elim_inl, Sum.elim_inr, add_sub_cancel_right]
    have hc : (a.1, v) ∈ S.Pperp := by
      rintro ⟨x, t⟩ hp
      have hp' : S.Psi x t = 0 := hp
      let z : Fin S.d → ℤ := fun j => t (Sum.inl j)
      let f : S.Fco := (x, fun i => ((∑ j, z j * S.α j i : ℤ) : ZMod (S.M i)),
        fun l => ((∑ j, z j * S.β j l + t (Sum.inr l) : ℤ) : ZMod S.Δ))
      have hf : f ∈ S.KTheta := by
        show S.Theta f = 0
        unfold ExtSetup.Theta
        have e1 : ∑ i, (f.2.1 i).val • S.y' i = ∑ i, (∑ j, z j * S.α j i) • S.y' i :=
          Finset.sum_congr rfl (fun i _ => val_intCast_smul (M_smul_y' S hS i) _)
        have e2 : ∑ l, (f.2.2 l).val • S.w l =
            ∑ l, (∑ j, z j * S.β j l + t (Sum.inr l)) • S.w l :=
          Finset.sum_congr rfl (fun l _ => val_intCast_smul (delta_smul_w S l) _)
        rw [e1, e2, ← hp']
        unfold ExtSetup.Psi
        rw [phi_apply, sum_smul_h, sum_smul_a]
        simp only [add_smul, Finset.sum_add_distrib]
        abel
      have h := ha f hf
      rw [phaseF_eq] at h
      show phaseCyc S.N a.1 x + pairT v t = 0
      rw [phaseCyc_eq, pairT_apply, ← h, add_assoc]
      congr 1
      have e2 : ∑ i, ZMod.toAddCircle (a.2.1 i * f.2.1 i) =
          ∑ i, (∑ j, z j * S.α j i) • ZMod.toAddCircle (a.2.1 i) :=
        Finset.sum_congr rfl (fun i _ => toAddCircle_mul_intCast _ _)
      have e3 : ∑ l, ZMod.toAddCircle (a.2.2 l * f.2.2 l) =
          ∑ l, (∑ j, z j * S.β j l + t (Sum.inr l)) • ZMod.toAddCircle (a.2.2 l) :=
        Finset.sum_congr rfl (fun l _ => toAddCircle_mul_intCast _ _)
      rw [e2, e3]
      simp only [v, Sum.elim_inl, Sum.elim_inr, smul_add, Finset.sum_add_distrib,
        sum_smul_sum_smul, add_smul]
      abel
    refine ⟨(a.1, v), hc, ?_⟩
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact xiSol_eq S hS hA hcong
    · funext l
      exact labelDelta_eq S (by simp [v])
  · -- additivity
    intro c hc c' hc'
    obtain ⟨ξ, hξ⟩ := cong_exists S hS hA hc
    obtain ⟨ξ', hξ'⟩ := cong_exists S hS hA hc'
    have hsum : S.Cong (c + c').2 (ξ + ξ') := by
      rw [cong_iff] at hξ hξ' ⊢
      intro j
      have h1 := hξ j
      have h2 := hξ' j
      unfold Tv at h1 h2 ⊢
      simp only [Prod.snd_add, Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib, h1, h2]
      abel
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · show S.xiSol (c + c').2 = S.xiSol c.2 + S.xiSol c'.2
      rw [xiSol_eq S hS hA hsum, xiSol_eq S hS hA hξ, xiSol_eq S hS hA hξ']
    · funext l
      show S.labelDelta ((c + c').2 (Sum.inr l)) =
        S.labelDelta (c.2 (Sum.inr l)) + S.labelDelta (c'.2 (Sum.inr l))
      apply labelDelta_eq S
      rw [map_add, toAddCircle_labelDelta S (delta_smul_q S hc l),
        toAddCircle_labelDelta S (delta_smul_q S hc' l)]
      rfl
