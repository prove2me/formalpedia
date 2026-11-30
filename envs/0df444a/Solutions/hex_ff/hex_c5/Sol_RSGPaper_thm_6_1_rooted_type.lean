-- Prove2me | solution 1 for RSGPaper.thm_6_1_rooted_type
-- status  : ACCEPTED   (prove)
-- author  : @sirawit
-- created : 2026-11-29T02:21:03.113561+00:00
-- url     : https://prove2.me/submissions/6623beb4-75b1-4962-9ecf-8236ff03328b

import Definitions.hex_c8.hex_d3.Def_rsg_paper_primitive
import Theorems.hex_f4.hex_37.Thm_RSGPaper_thm_3_2_supporting_subgroup_criterion
import Mathlib.GroupTheory.GroupAction.Blocks
import Mathlib.GroupTheory.GroupAction.Primitive
import Mathlib.Tactic.Group

open RSGRecognition

set_option autoImplicit false

namespace RSGPaper.Thm61R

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

end RSGPaper.Thm61R

open RSGPaper RSGPaper.Thm61R in
theorem solution {V V' : Type} [Finite V] [Finite V'] (G : SimpleGraph V)
    (G' : SimpleGraph V') (hconn : G.Connected) (hedge : G.edgeSet.Nonempty)
    (hconn' : G'.Connected) (hedge' : G'.edgeSet.Nonempty)
    (σ : Index G → GraphAut G) (σ' : Index G' → GraphAut G')
    (hσ : IsPrimitiveSystem G σ) (hσ' : IsPrimitiveSystem G' σ') (o : V) (o' : V') :
    (∃ e : V ≃ V', e o = o' ∧ ∀ x y, e (vertexOp σ x y) = vertexOp σ' (e x) (e y)) ↔
      ∃ ψ : displacementGroup (vertexLabel σ) ≃* displacementGroup (vertexLabel σ'),
        ∀ n m : displacementGroup (vertexLabel σ),
          m.val = vertexLabel σ o * n.val * (vertexLabel σ o)⁻¹ →
            (ψ m).val = vertexLabel σ' o' * (ψ n).val * (vertexLabel σ' o')⁻¹ := by
  classical
  set N := displacementGroup (vertexLabel σ)
  set N' := displacementGroup (vertexLabel σ')
  constructor
  · rintro ⟨e, heo, hop⟩
    let Φ := e.permCongrHom
    have hΦ : ∀ p : Equiv.Perm V, Φ p = e.permCongr p := fun _ => rfl
    have hlab : ∀ x, Φ (vertexLabel σ x) = vertexLabel σ' (e x) := by
      intro x
      apply Equiv.ext
      intro y'
      rw [hΦ, Equiv.permCongr_apply]
      have := hop x (e.symm y')
      rw [e.apply_symm_apply] at this
      exact this
    have hmap : N.map Φ.toMonoidHom = N' := by
      simp only [N, N', displacementGroup]
      rw [MonoidHom.map_closure]
      congr 1
      ext g
      simp only [Set.mem_image, Set.mem_range, Prod.exists]
      constructor
      · rintro ⟨_, ⟨x, y, rfl⟩, rfl⟩
        refine ⟨e x, e y, ?_⟩
        show vertexLabel σ' (e x) * vertexLabel σ' (e y) = Φ (vertexLabel σ x * vertexLabel σ y)
        rw [map_mul, hlab, hlab]
      · rintro ⟨x', y', rfl⟩
        refine ⟨_, ⟨e.symm x', e.symm y', rfl⟩, ?_⟩
        show Φ (vertexLabel σ (e.symm x') * vertexLabel σ (e.symm y')) = _
        rw [map_mul, hlab, hlab, e.apply_symm_apply, e.apply_symm_apply]
    let ψ := (Φ.subgroupMap N).trans (MulEquiv.subgroupCongr hmap)
    have hψ : ∀ n : N, (ψ n).val = Φ n.val := fun _ => rfl
    refine ⟨ψ, fun n m hm => ?_⟩
    rw [hψ, hψ, hm, map_mul, map_mul, map_inv, hlab, heo]
  · rintro ⟨ψ, hψ⟩
    set s := vertexLabel σ o
    set s' := vertexLabel σ' o'
    have htr := transitive_of_normal hσ displacement_le_W (displacement_ne_bot hσ.1 hedge)
      (displacement_normal hσ.1)
    have htr' := transitive_of_normal hσ' displacement_le_W (displacement_ne_bot hσ'.1 hedge')
      (displacement_normal hσ'.1)
    -- the inverse also intertwines the root conjugations
    have hψ' : ∀ n' m' : N', m'.val = s' * n'.val * s'⁻¹ →
        (ψ.symm m').val = s * (ψ.symm n').val * s⁻¹ := by
      intro n' m' hm'
      let m₀ : N := ⟨s * (ψ.symm n').val * s⁻¹, conj_root_mem hσ.1 o (ψ.symm n').property⟩
      have h1 := hψ (ψ.symm n') m₀ rfl
      rw [MulEquiv.apply_symm_apply, ← hm'] at h1
      have : ψ m₀ = m' := Subtype.ext h1
      rw [← this, MulEquiv.symm_apply_apply]
    -- transfer of orbit equalities
    have transfer : ∀ n m : N, n.val o = m.val o ↔ (ψ n).val o' = (ψ m).val o' := by
      intro n m
      rw [orbit_eq_iff hσ hedge o n.property m.property,
        orbit_eq_iff hσ' hedge' o' (ψ n).property (ψ m).property]
      have hval : (ψ n).val⁻¹ * (ψ m).val = (ψ (n⁻¹ * m)).val := by
        rw [map_mul, map_inv]; rfl
      rw [hval]
      constructor
      · intro h
        exact (hψ (n⁻¹ * m) (n⁻¹ * m) h.symm).symm
      · intro h
        have := hψ' (ψ (n⁻¹ * m)) (ψ (n⁻¹ * m)) h.symm
        rw [MulEquiv.symm_apply_apply] at this
        exact this.symm
    choose nx hnx using fun x => htr o x
    choose nx' hnx' using fun x' => htr' o' x'
    let f : V → V' := fun x => (ψ ⟨nx x, hnx x |>.1⟩).val o'
    let g : V' → V := fun x' => (ψ.symm ⟨nx' x', hnx' x' |>.1⟩).val o
    have f_spec : ∀ n : N, f (n.val o) = (ψ n).val o' := by
      intro n
      exact (transfer _ n).mp (hnx (n.val o)).2
    have g_spec : ∀ n' : N', g (n'.val o') = (ψ.symm n').val o := by
      intro n'
      apply (transfer _ _).mpr
      rw [MulEquiv.apply_symm_apply, MulEquiv.apply_symm_apply]
      exact (hnx' (n'.val o')).2
    let e : V ≃ V' :=
      { toFun := f
        invFun := g
        left_inv := fun x => by
          show g (f x) = x
          rw [show f x = (ψ ⟨nx x, (hnx x).1⟩).val o' from rfl, g_spec,
            MulEquiv.symm_apply_apply]
          exact (hnx x).2
        right_inv := fun x' => by
          show f (g x') = x'
          rw [show g x' = (ψ.symm ⟨nx' x', (hnx' x').1⟩).val o from rfl, f_spec,
            MulEquiv.apply_symm_apply]
          exact (hnx' x').2 }
    refine ⟨e, ?_, ?_⟩
    · show f o = o'
      have := f_spec 1
      rw [map_one] at this
      exact this
    · intro x y
      show f (vertexOp σ x y) = vertexOp σ' (f x) (f y)
      obtain ⟨n, hn, rfl⟩ := htr o x
      obtain ⟨m, hm, rfl⟩ := htr o y
      let nN : N := ⟨n, hn⟩
      let mN : N := ⟨m, hm⟩
      let t : N := ⟨s * (nN⁻¹ * mN).val * s⁻¹, conj_root_mem hσ.1 o (nN⁻¹ * mN).property⟩
      have ht := hψ (nN⁻¹ * mN) t rfl
      rw [op_coset hσ.1 o (displacement_le_W hn)]
      have hc : (n * (s * (n⁻¹ * m) * s⁻¹)) = (nN * t).val := rfl
      rw [hc, f_spec, show f (n o) = (ψ nN).val o' from f_spec nN,
        show f (m o) = (ψ mN).val o' from f_spec mN,
        op_coset hσ'.1 o' (displacement_le_W (ψ nN).property), map_mul]
      show ((ψ nN).val * (ψ t).val) o' = _
      rw [ht, map_mul, map_inv]
      rfl
