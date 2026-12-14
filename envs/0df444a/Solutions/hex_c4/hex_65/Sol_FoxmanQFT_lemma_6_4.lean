-- Prove2me | solution 1 for FoxmanQFT.lemma_6_4
-- status  : ACCEPTED   (disprove)
-- author  : @kaiyue
-- created : 2026-12-14T14:28:17.60002+00:00
-- url     : https://prove2.me/submissions/3df4f89f-04d9-4da6-aa02-1d57b58014f6

import Definitions.hex_e3.hex_6b.Def_FoxmanQFT_Section6

open SemisimpleQFT

namespace C465dc5c

variable {n : ℕ}

/-- columns in `K` are cut into two singletons, the others are vertical strands -/
def DK (K : Fin n → Prop) : Diagram n where
  r u v := u = v ∨ (u.2 = v.2 ∧ ¬ K u.2)
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro u v (h | ⟨h1, h2⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨h1.symm, h1 ▸ h2⟩
    · rintro u v w (h | ⟨h1, h2⟩) (h' | ⟨h1', h2'⟩)
      · exact Or.inl (h.trans h')
      · subst h; exact Or.inr ⟨h1', h2'⟩
      · subst h'; exact Or.inr ⟨h1, h2⟩
      · exact Or.inr ⟨h1.trans h1', h2⟩

/-- isolate the top vertices of the columns in `K` -/
def isoK (K : Fin n → Prop) (B : Diagram n) : Diagram n where
  r u v := u = v ∨ (¬ (u.1 = false ∧ K u.2) ∧ ¬ (v.1 = false ∧ K v.2) ∧ B u v)
  iseqv := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro u v (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨h2, h1, B.iseqv.symm h3⟩
    · rintro u v w (h | ⟨h1, h2, h3⟩) (h' | ⟨h1', h2', h3'⟩)
      · exact Or.inl (h.trans h')
      · subst h; exact Or.inr ⟨h1', h2', h3'⟩
      · subst h'; exact Or.inr ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h2', B.iseqv.trans h3 h3'⟩

theorem DK_apply (K : Fin n → Prop) (u v : Vertex n) :
    DK K u v ↔ (u = v ∨ (u.2 = v.2 ∧ ¬ K u.2)) := Iff.rfl

theorem isoK_apply (K : Fin n → Prop) (B : Diagram n) (u v : Vertex n) :
    isoK K B u v ↔ (u = v ∨ (¬ (u.1 = false ∧ K u.2) ∧ ¬ (v.1 = false ∧ K v.2) ∧ B u v)) :=
  Iff.rfl

theorem comp_apply (D₁ D₂ : Diagram n) (u v : Vertex n) :
    comp D₁ D₂ u v ↔ Relation.EqvGen (stackRel D₁ D₂) (outer u) (outer v) := Iff.rfl

theorem comp_DK (K : Fin n → Prop) (B : Diagram n) : comp (DK K) B = isoK K B := by
  let X : Fin 3 × Fin n → Prop := fun a => a.1 = 0 ∧ K a.2
  let φ : Fin 3 × Fin n → Vertex n := fun a => (decide (a.1 = 2), a.2)
  let R : Fin 3 × Fin n → Fin 3 × Fin n → Prop :=
    fun a b => a = b ∨ (¬ X a ∧ ¬ X b ∧ B (φ a) (φ b))
  have hR : Equivalence R := by
    refine ⟨fun _ => Or.inl rfl, ?_, ?_⟩
    · rintro a b (h | ⟨h1, h2, h3⟩)
      · exact Or.inl h.symm
      · exact Or.inr ⟨h2, h1, B.iseqv.symm h3⟩
    · rintro a b c (h | ⟨h1, h2, h3⟩) (h' | ⟨h1', h2', h3'⟩)
      · exact Or.inl (h.trans h')
      · subst h; exact Or.inr ⟨h1', h2', h3'⟩
      · subst h'; exact Or.inr ⟨h1, h2, h3⟩
      · exact Or.inr ⟨h1, h2', B.iseqv.trans h3 h3'⟩
  have hφu : ∀ w : Vertex n, φ (upper w) = (false, w.2) := by
    intro w; rcases w with ⟨b, j⟩; cases b <;> rfl
  have hφl : ∀ w : Vertex n, φ (lower w) = w := by
    intro w; rcases w with ⟨b, j⟩; cases b <;> rfl
  have hφo : ∀ w : Vertex n, φ (outer w) = w := by
    intro w; rcases w with ⟨b, j⟩; cases b <;> rfl
  have hXu : ∀ w : Vertex n, X (upper w) → K w.2 := by
    intro w h; exact h.2
  have hXl : ∀ w : Vertex n, ¬ X (lower w) := by
    intro w; rcases w with ⟨b, j⟩; cases b <;> simp [X, lower]
  have hXo : ∀ w : Vertex n, X (outer w) ↔ (w.1 = false ∧ K w.2) := by
    intro w; rcases w with ⟨b, j⟩; cases b <;> simp [X, outer]
  have hupper_lower : ∀ j : Fin n, upper ((true, j) : Vertex n) = lower ((false, j) : Vertex n) := by
    intro j; rfl
  have h1 : ∀ a b, Relation.EqvGen (stackRel (DK K) B) a b → R a b := by
    intro a b h
    induction h with
    | rel x y hxy =>
      rcases hxy with ⟨u, v, rfl, rfl, huv⟩ | ⟨u, v, rfl, rfl, huv⟩
      · rcases huv with h | ⟨h1, h2⟩
        · subst h; exact Or.inl rfl
        · refine Or.inr ⟨fun hx => h2 (hXu u hx), fun hx => h2 (h1 ▸ hXu v hx), ?_⟩
          rw [hφu, hφu, h1]
      · refine Or.inr ⟨hXl u, hXl v, ?_⟩
        rw [hφl, hφl]; exact huv
    | refl x => exact Or.inl rfl
    | symm x y _ ih => exact hR.symm ih
    | trans x y z _ _ ih1 ih2 => exact hR.trans ih1 ih2
  have hconn : ∀ a, ¬ X a → Relation.EqvGen (stackRel (DK K) B) a (lower (φ a)) := by
    rintro ⟨r, j⟩ ha
    fin_cases r
    · -- top row
      have hK : ¬ K j := fun hk => ha ⟨rfl, hk⟩
      apply Relation.EqvGen.rel
      refine Or.inl ⟨(false, j), (true, j), rfl, rfl, Or.inr ⟨rfl, hK⟩⟩
    · exact Relation.EqvGen.refl _
    · exact Relation.EqvGen.refl _
  have h2 : ∀ a b, R a b → Relation.EqvGen (stackRel (DK K) B) a b := by
    rintro a b (h | ⟨ha, hb, hab⟩)
    · subst h; exact Relation.EqvGen.refl _
    · refine Relation.EqvGen.trans _ _ _ (hconn a ha) ?_
      refine Relation.EqvGen.trans _ _ _ ?_ (Relation.EqvGen.symm _ _ (hconn b hb))
      exact Relation.EqvGen.rel _ _ (Or.inr ⟨φ a, φ b, rfl, rfl, hab⟩)
  apply Setoid.ext
  intro u v
  rw [comp_apply, isoK_apply]
  constructor
  · intro h
    rcases h1 _ _ h with h | ⟨ha, hb, hab⟩
    · left
      rcases u with ⟨b1, j1⟩; rcases v with ⟨b2, j2⟩
      cases b1 <;> cases b2 <;> simp [outer] at h ⊢ <;> first | exact h | exact absurd h (by decide)
    · right
      rw [hXo] at ha hb
      rw [hφo, hφo] at hab
      exact ⟨ha, hb, hab⟩
  · rintro (h | ⟨ha, hb, hab⟩)
    · subst h; exact Relation.EqvGen.refl _
    · apply h2
      right
      rw [hXo, hXo, hφo, hφo]
      exact ⟨ha, hb, hab⟩


theorem one_apply' (u v : Vertex n) : one n u v ↔ u.2 = v.2 := Iff.rfl

theorem isoK_isoK (K K' K'' : Fin n → Prop) (h : ∀ i, K'' i ↔ K i ∨ K' i) (B : Diagram n) :
    isoK K (isoK K' B) = isoK K'' B := by
  apply Setoid.ext
  intro u v
  simp only [isoK_apply, h]
  tauto

theorem isoK_one (K : Fin n → Prop) : isoK K (one n) = DK K := by
  apply Setoid.ext
  rintro ⟨a, i⟩ ⟨b, j⟩
  simp only [isoK_apply, DK_apply, one_apply']
  by_cases hij : i = j
  · subst hij
    cases a <;> cases b <;> simp
  · simp [hij]

theorem isoK_of_not (K : Fin n → Prop) (hK : ∀ i, ¬ K i) (B : Diagram n) : isoK K B = B := by
  apply Setoid.ext
  intro u v
  simp only [isoK_apply, hK, and_false, not_false_eq_true, true_and]
  constructor
  · rintro (h | h)
    · subst h; exact B.iseqv.refl _
    · exact h
  · exact Or.inr

theorem DK_inj {K K' : Fin n → Prop} (h : DK K = DK K') (i : Fin n) : K i ↔ K' i := by
  have h1 : DK K (false, i) (true, i) ↔ DK K' (false, i) (true, i) := by rw [h]
  rw [DK_apply, DK_apply] at h1
  simp at h1
  tauto

/-! ### `n = 2`, parameter `d = 1` -/

theorem leftMul_one_apply (D C B : Diagram n) :
    leftMul 1 D C B = if comp D B = C then 1 else 0 := by
  simp [leftMul]

theorem leftMul_one_mul (D D' D'' : Diagram n) (h : ∀ B, comp D (comp D' B) = comp D'' B) :
    leftMul 1 D * leftMul 1 D' = leftMul 1 D'' := by
  ext C B
  rw [Matrix.mul_apply, Finset.sum_eq_single (comp D' B)]
  · simp only [leftMul_one_apply, if_true, mul_one, h]
  · intro X _ hX
    rw [leftMul_one_apply D' X B, if_neg (Ne.symm hX), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

def Kp (K : Bool × Bool) : Fin 2 → Prop := fun i => if i = 0 then K.1 = true else K.2 = true

abbrev Mat := Matrix (Diagram 2) (Diagram 2) ℂ

noncomputable def L (K : Bool × Bool) : Mat := leftMul 1 (DK (Kp K))

def bor (K K' : Bool × Bool) : Bool × Bool := (K.1 || K'.1, K.2 || K'.2)

theorem Kp_bor (K K' : Bool × Bool) (i : Fin 2) : Kp (bor K K') i ↔ Kp K i ∨ Kp K' i := by
  unfold Kp bor
  split_ifs <;> simp [Bool.or_eq_true]

theorem L_mul (K K' : Bool × Bool) : L K * L K' = L (bor K K') := by
  apply leftMul_one_mul
  intro B
  rw [comp_DK, comp_DK, comp_DK, isoK_isoK _ _ _ (fun i => Kp_bor K K' i)]

theorem L_ff : L (false, false) = 1 := by
  ext C B
  have hK : ∀ i, ¬ Kp (false, false) i := by
    intro i; unfold Kp; split_ifs <;> simp
  rw [L, leftMul_one_apply, comp_DK, isoK_of_not (Kp (false, false)) hK, Matrix.one_apply]
  by_cases h : B = C
  · subst h; simp
  · rw [if_neg h, if_neg (Ne.symm h)]

theorem DK_Kp_inj {K J : Bool × Bool} (h : DK (Kp K) = DK (Kp J)) : K = J := by
  have h0 := DK_inj h 0
  have h1 := DK_inj h 1
  have e0 : ∀ K : Bool × Bool, Kp K 0 ↔ K.1 = true := fun K => by simp [Kp]
  have e1 : ∀ K : Bool × Bool, Kp K 1 ↔ K.2 = true := fun K => by
    simp only [Kp]; rw [if_neg (by decide)]
  rw [e0, e0] at h0
  rw [e1, e1] at h1
  rcases K with ⟨a, b⟩; rcases J with ⟨c, e⟩
  cases a <;> cases b <;> cases c <;> cases e <;> simp_all

theorem comp_DK_one (K : Bool × Bool) : comp (DK (Kp K)) (one 2) = DK (Kp K) := by
  rw [comp_DK, isoK_one]

theorem L_apply_one (K : Bool × Bool) (D : Diagram 2) :
    L K D (one 2) = if DK (Kp K) = D then 1 else 0 := by
  rw [L, leftMul_one_apply, comp_DK_one]

theorem ite_DK (K J : Bool × Bool) :
    (if DK (Kp K) = DK (Kp J) then (1 : ℂ) else 0) = if K = J then 1 else 0 := by
  by_cases h : K = J
  · subst h; simp
  · rw [if_neg h, if_neg (fun e => h (DK_Kp_inj e))]

def le2 (J u : Bool × Bool) : Bool := (!J.1 || u.1) && (!J.2 || u.2)

/-- the character `u` of the commutative algebra spanned by the `L K` -/
noncomputable def chiL (u : Bool × Bool) : Mat →ₗ[ℂ] ℂ where
  toFun x := ∑ J ∈ Finset.univ.filter (fun J => le2 J u = true), x (DK (Kp J)) (one 2)
  map_add' x y := by
    simp only [Matrix.add_apply, Finset.sum_add_distrib]
  map_smul' c x := by
    simp only [Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]

theorem chiL_apply (u : Bool × Bool) (x : Mat) :
    chiL u x = ∑ J ∈ Finset.univ.filter (fun J => le2 J u = true), x (DK (Kp J)) (one 2) := rfl

theorem chi_L (u K : Bool × Bool) : chiL u (L K) = if le2 K u = true then 1 else 0 := by
  rw [chiL_apply]
  simp only [L_apply_one, ite_DK]
  rw [Finset.sum_ite_eq]
  simp

theorem le2_bor (K K' u : Bool × Bool) : le2 (bor K K') u = (le2 K u && le2 K' u) := by
  rcases K with ⟨_|_, _|_⟩ <;> rcases K' with ⟨_|_, _|_⟩ <;> rcases u with ⟨_|_, _|_⟩ <;> rfl

noncomputable def E : Bool × Bool → Mat
  | (false, false) => L (false, false) - L (true, false) - L (false, true) + L (true, true)
  | (true, false) => L (true, false) - L (true, true)
  | (false, true) => L (false, true) - L (true, true)
  | (true, true) => L (true, true)

theorem chi_E (u v : Bool × Bool) : chiL u (E v) = if u = v then 1 else 0 := by
  rcases v with ⟨_|_, _|_⟩ <;>
  simp only [E, map_sub, map_add, chi_L] <;>
  rcases u with ⟨_|_, _|_⟩ <;> norm_num [le2]

abbrev S : Submodule ℂ Mat := Submodule.span ℂ (Set.range L)

theorem L_mem (K : Bool × Bool) : L K ∈ S := Submodule.subset_span ⟨K, rfl⟩

theorem decomp {x : Mat} (hx : x ∈ S) : x = ∑ u : Bool × Bool, chiL u x • E u := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨K, rfl⟩ := hx
    simp only [chi_L]
    rcases K with ⟨_|_, _|_⟩ <;> simp [Fintype.sum_prod_type, Fintype.sum_bool, E, le2] <;> abel
  | zero => simp
  | add x y _ _ hx hy =>
    conv_lhs => rw [hx, hy]
    simp only [map_add, add_smul, Finset.sum_add_distrib]
  | smul c x _ hx =>
    conv_lhs => rw [hx]
    simp only [map_smul, smul_eq_mul, Finset.smul_sum, smul_smul]

theorem mul_mem_S {x y : Mat} (hx : x ∈ S) (hy : y ∈ S) : x * y ∈ S := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨K, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy => obtain ⟨K', rfl⟩ := hy; rw [L_mul]; exact L_mem _
    | zero => rw [mul_zero]; exact S.zero_mem
    | add y z _ _ h1 h2 => rw [mul_add]; exact S.add_mem h1 h2
    | smul c y _ h => rw [mul_smul_comm]; exact S.smul_mem c h
  | zero => rw [zero_mul]; exact S.zero_mem
  | add x z _ _ h1 h2 => rw [add_mul]; exact S.add_mem h1 h2
  | smul c x _ h => rw [smul_mul_assoc]; exact S.smul_mem c h

theorem chi_mul (u : Bool × Bool) {x y : Mat} (hx : x ∈ S) (hy : y ∈ S) :
    chiL u (x * y) = chiL u x * chiL u y := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨K, rfl⟩ := hx
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨K', rfl⟩ := hy
      rw [L_mul, chi_L, chi_L, chi_L, le2_bor]
      cases hK : le2 K u <;> cases hK' : le2 K' u <;> simp
    | zero => simp
    | add y z _ _ h1 h2 => rw [mul_add, map_add, map_add, h1, h2, mul_add]
    | smul c y _ h => rw [mul_smul_comm, map_smul, map_smul, h, smul_eq_mul, smul_eq_mul]; ring
  | zero => simp
  | add x z _ _ h1 h2 => rw [add_mul, map_add, map_add, h1, h2, add_mul]
  | smul c x _ h => rw [smul_mul_assoc, map_smul, map_smul, h, smul_eq_mul, smul_eq_mul]; ring

theorem one_mem_S : (1 : Mat) ∈ S := by
  rw [← L_ff]; exact L_mem _

noncomputable def Big : Subalgebra ℂ Mat :=
  S.toSubalgebra one_mem_S (fun _ _ hx hy => mul_mem_S hx hy)

theorem mem_Big {x : Mat} : x ∈ Big ↔ x ∈ S := Iff.rfl

theorem chi_one (u : Bool × Bool) : chiL u 1 = 1 := by
  rw [← L_ff, chi_L]; rcases u with ⟨_|_, _|_⟩ <;> rfl

theorem chi_algebraMap (u : Bool × Bool) (c : ℂ) : chiL u (algebraMap ℂ Mat c) = c := by
  rw [Algebra.algebraMap_eq_smul_one, map_smul, chi_one, smul_eq_mul, mul_one]

/-! ### The Fourier data -/

section FD

variable (A : Subalgebra ℂ Mat) (hA : A ≤ Big) {J : Type} [Fintype J] [DecidableEq J]
  (g : J → Bool × Bool)

noncomputable def repHom : A →ₐ[ℂ] Matrix J J ℂ where
  toFun x := Matrix.diagonal (fun j => chiL (g j) x.1)
  map_one' := by
    simp only [OneMemClass.coe_one, chi_one, Matrix.diagonal_one]
  map_mul' x y := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext j
    exact chi_mul (g j) (hA x.2) (hA y.2)
  map_zero' := by
    simp only [ZeroMemClass.coe_zero, map_zero, Matrix.diagonal_zero]
  map_add' x y := by
    simp only [Subalgebra.coe_add, map_add, Matrix.diagonal_add]
  commutes' c := by
    simp only [Subalgebra.coe_algebraMap, chi_algebraMap]
    rw [Matrix.algebraMap_eq_diagonal]
    rfl

theorem repHom_apply (x : A) (i j : J) :
    repHom A hA g x i j = if i = j then chiL (g i) x.1 else 0 :=
  Matrix.diagonal_apply _ i j

variable (hE : ∀ u, E u ∈ A) {Λ : Type} (lab : J → Λ) (hlab : Function.Surjective lab)
  (hinj : ∀ i j, lab i = lab j → i = j) (hg : Function.Bijective g)

noncomputable def mkFD : FourierData A Λ J where
  lab := lab
  rep := repHom A hA g
  lab_surjective := hlab
  rep_block a i j h := by
    rw [repHom_apply, if_neg (fun e => h (congrArg lab e))]
  rep_injective := by
    intro x y hxy
    have h1 : ∀ u, chiL u x.1 = chiL u y.1 := by
      intro u
      obtain ⟨j, rfl⟩ := hg.2 u
      have := congrFun (congrFun hxy j) j
      rw [repHom_apply, repHom_apply, if_pos rfl, if_pos rfl] at this
      exact this
    apply Subtype.ext
    rw [decomp (hA x.2), decomp (hA y.2)]
    simp only [h1]
  rep_surjective M hM := by
    refine ⟨⟨∑ j : J, M j j • E (g j), A.sum_mem (fun j _ => A.smul_mem (hE _) _)⟩, ?_⟩
    ext i k
    rw [repHom_apply]
    simp only [map_sum, map_smul, chi_E, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hik : i = k
    · subst hik
      rw [if_pos rfl, Finset.sum_eq_single i]
      · simp
      · intro j _ hj
        rw [if_neg (fun e => hj (hg.1 e).symm)]
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hik]
      exact (hM i k (fun e => hik (hinj i k e))).symm

theorem mkFD_rep (x : A) (i j : J) :
    (mkFD A hA g hE lab hlab hinj hg).rep x i j = if i = j then chiL (g i) x.1 else 0 :=
  repHom_apply A hA g x i j

theorem mkFD_E (i : J) : ((mkFD A hA g hE lab hlab hinj hg).E i i).1 = E (g i) := by
  set F := mkFD A hA g hE lab hlab hinj hg
  have hrep := F.rep_E (i := i) (j := i) rfl
  have hchi : ∀ u, chiL u (F.E i i).1 = if u = g i then 1 else 0 := by
    intro u
    obtain ⟨j, rfl⟩ := hg.2 u
    have := congrFun (congrFun hrep j) j
    rw [mkFD_rep, if_pos rfl, Matrix.single_apply] at this
    rw [this]
    by_cases hij : i = j
    · subst hij; simp
    · rw [if_neg (fun h => hij h.1), if_neg (fun h => hij (hg.1 h).symm)]
  rw [decomp (hA (F.E i i).2)]
  simp only [hchi, ite_smul, one_smul, zero_smul]
  rw [Finset.sum_ite_eq']
  simp

end FD

/-! ### The Bratteli diagram and the Gelfand–Tsetlin system -/

def B4 : Bratteli (Bool × Bool) where
  vert _ _ := True
  edge _ v w := v = w

theorem path_const {t : ℕ} (P : B4.Path t) :
    ∀ (k : ℕ) (hk : k < t + 1), P.1 ⟨k, hk⟩ = P.1 ⟨0, Nat.succ_pos t⟩ := by
  intro k
  induction k with
  | zero => intro hk; rfl
  | succ k ih =>
    intro hk
    have he : P.1 (Fin.castSucc ⟨k, by omega⟩) = P.1 (Fin.succ ⟨k, by omega⟩) :=
      P.2.2 ⟨k, by omega⟩
    rw [← ih (by omega)]
    exact he.symm

theorem path_eq_last {t : ℕ} (P : B4.Path t) (i : Fin (t + 1)) : P.1 i = P.last := by
  have h1 := path_const P i.1 i.2
  have h2 := path_const P t (Nat.lt_succ_self t)
  unfold Bratteli.Path.last
  rw [show Fin.last t = ⟨t, Nat.lt_succ_self t⟩ from rfl, h2]
  exact h1

theorem path_ext {t : ℕ} {P Q : B4.Path t} (h : P.last = Q.last) : P = Q := by
  apply Subtype.ext
  funext i
  rw [path_eq_last P i, path_eq_last Q i, h]

theorem trunc_last {t : ℕ} (P : B4.Path (t + 1)) : P.trunc.last = P.last :=
  path_eq_last P _

def cpath (t : ℕ) (v : Bool × Bool) : B4.Path t := ⟨fun _ => v, fun _ => trivial, fun _ => rfl⟩

def S0 : Set (Diagram 2) := {DK (Kp (true, false)), DK (Kp (false, true))}

def S1 : Set (Diagram 2) := {DK (Kp (true, false)), DK (Kp (false, true)), DK (Kp (true, true))}

def lev (t : ℕ) : Set (Diagram 2) := if t = 0 then S0 else S1

theorem lev_sub (t : ℕ) : lev t ⊆ S1 := by
  unfold lev
  split_ifs
  · intro D hD
    simp only [S0, Set.mem_insert_iff, Set.mem_singleton_iff] at hD
    simp only [S1, Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · exact le_rfl

theorem lev_mono : ∀ t, lev t ⊆ lev (t + 1) := by
  intro t
  rw [show lev (t + 1) = S1 from if_neg (Nat.succ_ne_zero t)]
  exact lev_sub t

theorem gen_mem (t : ℕ) : DK (Kp (true, false)) ∈ lev t ∧ DK (Kp (false, true)) ∈ lev t := by
  unfold lev
  split_ifs <;> simp [S0, S1]

theorem alg_le_Big (t : ℕ) : diagramAlgebra (lev t) 1 ≤ Big := by
  apply Algebra.adjoin_le
  rintro _ ⟨D, hD, rfl⟩
  have := lev_sub t hD
  simp only [S1, Set.mem_insert_iff, Set.mem_singleton_iff] at this
  rcases this with rfl | rfl | rfl <;> exact L_mem _

theorem L_mem_alg (t : ℕ) (K : Bool × Bool) : L K ∈ diagramAlgebra (lev t) 1 := by
  have h1 : L (true, false) ∈ diagramAlgebra (lev t) 1 :=
    Algebra.subset_adjoin ⟨_, (gen_mem t).1, rfl⟩
  have h2 : L (false, true) ∈ diagramAlgebra (lev t) 1 :=
    Algebra.subset_adjoin ⟨_, (gen_mem t).2, rfl⟩
  rcases K with ⟨_ | _, _ | _⟩
  · rw [L_ff]; exact Subalgebra.one_mem _
  · exact h2
  · exact h1
  · have : L (true, true) = L (true, false) * L (false, true) := by rw [L_mul]; rfl
    rw [this]
    exact Subalgebra.mul_mem _ h1 h2

theorem E_mem_alg (t : ℕ) (u : Bool × Bool) : E u ∈ diagramAlgebra (lev t) 1 := by
  rcases u with ⟨_ | _, _ | _⟩
  · exact Subalgebra.add_mem _ (Subalgebra.sub_mem _ (Subalgebra.sub_mem _ (L_mem_alg t _)
      (L_mem_alg t _)) (L_mem_alg t _)) (L_mem_alg t _)
  · exact Subalgebra.sub_mem _ (L_mem_alg t _) (L_mem_alg t _)
  · exact Subalgebra.sub_mem _ (L_mem_alg t _) (L_mem_alg t _)
  · exact L_mem_alg t _

noncomputable def FF (t : ℕ) : FourierData (diagramAlgebra (lev t) 1) (B4.Vtx t) (B4.Path t) :=
  mkFD (diagramAlgebra (lev t) 1) (alg_le_Big t) (fun P => P.last) (E_mem_alg t)
    (fun P => (⟨P.last, trivial⟩ : B4.Vtx t))
    (by intro v; exact ⟨cpath t v.1, rfl⟩)
    (by intro i j h; exact path_ext (congrArg Subtype.val h))
    ⟨fun i j h => path_ext h, fun v => ⟨cpath t v, rfl⟩⟩

theorem FF_rep (t : ℕ) (x : diagramAlgebra (lev t) 1) (i j : B4.Path t) :
    (FF t).rep x i j = if i = j then chiL i.last x.1 else 0 :=
  mkFD_rep _ _ _ _ _ _ _ _ x i j

theorem FF_E (t : ℕ) (i : B4.Path t) : ((FF t).E i i).1 = E i.last :=
  mkFD_E _ _ _ _ _ _ _ _ i

noncomputable def G0 : GTSystem 1 (fun t => diagramAlgebra (lev t) 1) B4 where
  F t _ := FF t
  lab_eq _ _ _ := rfl
  adapted t _ x hx hx' p q hpq := by
    have hpq' : p = q := path_ext hpq
    subst hpq'
    refine ⟨fun _ => ?_, fun h => absurd rfl h⟩
    rw [FF_rep, FF_rep, if_pos rfl, if_pos rfl, trunc_last]

/-! ### Norms -/

theorem scale_one' (D : Diagram 2) : scale 1 D = 1 := by
  simp [scale]

theorem coord_apply' (S' : Set (Diagram 2)) (x : diagramAlgebra S' 1) (D : S') :
    (diagBasis S' 1).coord x D = x.1 D.1 (one 2) := by
  show x.1 D.1 (one 2) / ((scale 1 D.1 : ℝ) : ℂ) = x.1 D.1 (one 2)
  rw [scale_one']
  simp

theorem norm_zero0 (y : diagramAlgebra (lev 0) 1) (hy : y.1 = L (true, true)) :
    (diagBasis (lev 0) 1).norm y = 0 := by
  unfold CompBasis.norm
  rw [Finset.sum_eq_zero, Real.sqrt_zero]
  intro D _
  have hD := D.2
  simp only [lev, if_pos rfl, S0, Set.mem_insert_iff, Set.mem_singleton_iff] at hD
  rw [coord_apply', hy, L_apply_one]
  rcases hD with h | h <;> rw [h, ite_DK] <;> simp

theorem norm_one1 (y : diagramAlgebra (lev 1) 1) (hy : y.1 = L (true, true)) :
    (diagBasis (lev 1) 1).norm y = 1 := by
  unfold CompBasis.norm
  have hmem : DK (Kp (true, true)) ∈ lev 1 := by simp [lev, S1]
  rw [Finset.sum_eq_single ⟨DK (Kp (true, true)), hmem⟩]
  · rw [coord_apply', hy, L_apply_one, if_pos rfl]
    simp
  · intro D _ hD
    rw [coord_apply', hy, L_apply_one, if_neg (fun e => hD (Subtype.ext e.symm))]
    simp
  · intro h; exact absurd (Finset.mem_univ _) h

end C465dc5c

namespace C465dc5c

open SemisimpleQFT FoxmanQFT
open scoped Matrix

/-- the coordinate vector of the diagram `D_{1}` on the level-0 diagrams -/
noncomputable def vv : lev 0 → ℂ := fun a => if a.1 = DK (Kp (true, false)) then 1 else 0

/-- the Fourier index `(ρ, P, Q)` with `ρ = (true, true)` and `P = Q` the constant path -/
noncomputable def p0 : (FF 1).Idx := ⟨(cpath 1 (true, true), cpath 1 (true, true)), rfl⟩

theorem vec_val (S' : Set (Diagram 2)) (D : S') : ((diagBasis S' 1).vec D).1 = leftMul 1 D.1 := by
  show (((scale 1 D.1 : ℝ) : ℂ) • leftMul 1 D.1) = leftMul 1 D.1
  rw [scale_one']
  simp

/-- an entry of `embedE` vanishes when the norm in its denominator vanishes -/
theorem embedE_zero_of {n' m' d' : ℕ} {level' : ℕ → Set (Diagram n')} {V' : Type} [Finite V']
    {B' : Bratteli V'} (G : ChainGT m' level' d' B') (t t' : ℕ) (ht : t ≤ t') (ht' : t' ≤ m')
    (p : (G.F t' ht').Idx) (q : (G.F t (ht.trans ht')).Idx)
    (h : restrict p.row t ht = q.row → restrict p.col t ht = q.col →
      (diagBasis (level' t) d').norm ((G.F t (ht.trans ht')).EI q) = 0) :
    embedE G t t' ht ht' p q = 0 := by
  first
  | have e : embedE G t t' ht ht' p q =
        if restrict p.row t ht = q.row ∧ restrict p.col t ht = q.col then
          (((diagBasis (level' t') d').norm ((G.F t' ht').EI p) /
            (diagBasis (level' t) d').norm ((G.F t (ht.trans ht')).EI q) : ℝ) : ℂ)
        else 0 := rfl
    rw [e, ite_eq_right_iff]
    intro hc
    rw [h hc.1 hc.2, div_zero, Complex.ofReal_zero]
  | unfold embedE
    rw [Matrix.of_apply, ite_eq_right_iff]
    intro hc
    rw [h hc.1 hc.2, div_zero, Complex.ofReal_zero]
  | simp only [embedE, Matrix.of_apply, ite_eq_right_iff]
    intro hc
    rw [h hc.1 hc.2, div_zero, Complex.ofReal_zero]

theorem idx_eq_tt (q : (FF 0).Idx)
    (h1 : restrict p0.row 0 (Nat.le_succ 0) = q.row)
    (h2 : restrict p0.col 0 (Nat.le_succ 0) = q.col) :
    ((FF 0).EI q).1 = L (true, true) := by
  have hr : q.row = cpath 0 (true, true) := h1.symm.trans (path_ext rfl)
  have hc : q.col = cpath 0 (true, true) := h2.symm.trans (path_ext rfl)
  show ((FF 0).E q.row q.col).1 = L (true, true)
  rw [hr, hc]
  exact FF_E 0 (cpath 0 (true, true))

theorem embed_row_zero (q : (G0.F 0 ((Nat.le_succ 0).trans (le_refl 1))).Idx) :
    embedE (m := 1) (level := lev) (d := 1) (B := B4) G0 0 1 (Nat.le_succ 0) (le_refl 1) p0 q
      = 0 := by
  apply embedE_zero_of
  intro h1 h2
  exact norm_zero0 _ (idx_eq_tt q h1 h2)

theorem lhs_zero (w : (G0.F 0 ((Nat.le_succ 0).trans (le_refl 1))).Idx → ℂ) :
    (embedE (m := 1) (level := lev) (d := 1) (B := B4) G0 0 1 (Nat.le_succ 0) (le_refl 1) *ᵥ w) p0
      = 0 := by
  simp only [Matrix.mulVec, dotProduct]
  apply Finset.sum_eq_zero
  intro q _
  rw [embed_row_zero q, zero_mul]

theorem rhs_one :
    ((FF 1).FTtilde (diagBasis (lev 1) 1) *ᵥ extendCoords (level := lev) (t := 0) (t' := 1) vv) p0
      = 1 := by
  simp only [Matrix.mulVec, dotProduct, FourierData.FTtilde, Matrix.of_apply]
  have hmem : DK (Kp (true, false)) ∈ lev 1 := (gen_mem 1).1
  have hmem0 : DK (Kp (true, false)) ∈ lev 0 := (gen_mem 0).1
  rw [Finset.sum_eq_single ⟨DK (Kp (true, false)), hmem⟩]
  · have hn1 : (diagBasis (lev 1) 1).norm ((FF 1).EI p0) = 1 :=
      norm_one1 _ (FF_E 1 (cpath 1 (true, true)))
    have hext : extendCoords (level := lev) (t := 0) (t' := 1) vv
        ⟨DK (Kp (true, false)), hmem⟩ = 1 := by
      simp only [extendCoords]
      rw [dif_pos hmem0]
      simp [vv]
    have hchi : chiL (p0.row.last)
        ((diagBasis (lev 1) 1).vec ⟨DK (Kp (true, false)), hmem⟩).1 = 1 := by
      rw [vec_val]
      show chiL (true, true) (L (true, false)) = 1
      rw [chi_L]
      simp [le2]
    rw [hn1, hext, FF_rep, if_pos (show p0.row = p0.col from rfl), hchi]
    simp
  · intro a _ ha
    have : extendCoords (level := lev) (t := 0) (t' := 1) vv a = 0 := by
      simp only [extendCoords]
      split_ifs with h
      · simp only [vv]
        rw [if_neg]
        intro e
        exact ha (Subtype.ext e)
      · rfl
    rw [this, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h

end C465dc5c

open SemisimpleQFT Matrix
open FoxmanQFT

theorem solution : ¬ (∀ {n m d : ℕ} {level : ℕ → Set (Diagram n)} {V : Type} [inst : Finite V]
    {B : Bratteli V} (hd : 0 < d) (hmono : ∀ t, level t ⊆ level (t + 1))
    (G : ChainGT m level d B),
    (∀ (t : ℕ) (ht : t + 1 ≤ m) (v : level t → ℂ),
      embedE G t (t + 1) (Nat.le_succ t) ht *ᵥ
          ((G.F t (by omega)).FTtilde (diagBasis (level t) d) *ᵥ v) =
        (G.F (t + 1) ht).FTtilde (diagBasis (level (t + 1)) d) *ᵥ extendCoords v) ∧
    (∀ (t t' t'' : ℕ) (h1 : t ≤ t') (h2 : t' ≤ t'') (h3 : t'' ≤ m),
      embedE G t' t'' h2 h3 * embedE G t t' h1 (h2.trans h3) =
        embedE G t t'' (h1.trans h2) h3)) := by
  intro H
  have H1 := (H (n := 2) (m := 1) (d := 1) (level := C465dc5c.lev) (V := Bool × Bool)
    (B := C465dc5c.B4) Nat.one_pos C465dc5c.lev_mono C465dc5c.G0).1 0 (le_refl 1) C465dc5c.vv
  have key := congrFun H1 C465dc5c.p0
  first
  | exact zero_ne_one ((C465dc5c.lhs_zero _).symm.trans (key.trans C465dc5c.rhs_one))
  | (rw [C465dc5c.lhs_zero, C465dc5c.rhs_one] at key; exact zero_ne_one key)
