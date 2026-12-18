-- Prove2me | solution 1 for WeldedTreeHard.observation_4_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:02:20.36277+00:00
-- url     : https://prove2.me/submissions/a97586cb-00dc-4e1a-8dc0-675cf55129f0

import Mathlib
import Definitions.hex_ae.hex_6b.Def_WeldedTreeHard_Fresh

set_option autoImplicit false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open WeldedPath WeldedPath.Supplement QAlgorithms WeldedInstance

namespace WTH412

open WeldedTreeHard

variable {n : ℕ}

/-! ### Support of a vector on a set of basis states -/

/-- `v` is supported on the basis states satisfying `P`. -/
def Supp {X : Type*} (P : X → Prop) (v : Hil X) : Prop := ∀ x, ¬ P x → v x = 0

lemma Supp_zero {X : Type*} (P : X → Prop) : Supp P (0 : Hil X) := by
  intro x _; rfl

lemma Supp_add {X : Type*} {P : X → Prop} {v w : Hil X} (hv : Supp P v) (hw : Supp P w) :
    Supp P (v + w) := by
  intro x hx
  rw [PiLp.add_apply, hv x hx, hw x hx, add_zero]

lemma Supp_sub {X : Type*} {P : X → Prop} {v w : Hil X} (hv : Supp P v) (hw : Supp P w) :
    Supp P (v - w) := by
  intro x hx
  rw [PiLp.sub_apply, hv x hx, hw x hx, sub_zero]

lemma Supp_smul {X : Type*} {P : X → Prop} (c : ℂ) {v : Hil X} (hv : Supp P v) :
    Supp P (c • v) := by
  intro x hx
  rw [PiLp.smul_apply, hv x hx, smul_zero]

lemma Supp_sum {X ι : Type*} {P : X → Prop} (s : Finset ι) (f : ι → Hil X)
    (h : ∀ i ∈ s, Supp P (f i)) : Supp P (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact Supp_zero P
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact Supp_add (h a (Finset.mem_insert_self a s))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma Supp_ket {X : Type*} [DecidableEq X] {P : X → Prop} (x : X) (hx : P x) :
    Supp P (WeldedPath.ket x) := by
  intro y hy
  have : y ≠ x := fun h => hy (h ▸ hx)
  simp [WeldedPath.ket, PiLp.single_apply, this]

lemma diagProj_of_Supp {X : Type*} [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P]
    (v : Hil X) (hv : Supp P v) : diagProj P v = v := by
  ext y
  unfold diagProj
  rw [ContinuousLinearMap.sum_apply]
  simp only [WeldedPath.ketBra, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WeldedPath.ket,
    EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]
  by_cases hy : P y
  · rw [Finset.sum_eq_single y]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩) h
  · rw [hv y hy]
    apply Finset.sum_eq_zero
    intro b hb
    have hb' : b ≠ y := by
      rintro rfl; exact hy (Finset.mem_filter.mp hb).2
    simp [Ne.symm hb']

lemma ketTensor_Supp {A X : Type*} {Q : X → Prop} (u : Hil A) (w : Hil X) (hw : Supp Q w) :
    Supp (fun p : A × X => Q p.2) (ketTensor u w) := by
  intro p hp
  show u p.1 * w p.2 = 0
  rw [hw p.2 hp, mul_zero]

lemma inner_ket_left {X : Type*} [Fintype X] [DecidableEq X] (a : X) (v : Hil X) :
    inner ℂ (WeldedPath.ket a) v = v a := by
  simp [WeldedPath.ket, EuclideanSpace.inner_single_left]

lemma partImg_Supp {X A : Type*} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    {P : X → Prop} (T : Hil A →L[ℂ] Hil A) (a : A) (set : A → X)
    (h : ∀ a', inner ℂ (WeldedPath.ket a') (T (WeldedPath.ket a)) ≠ 0 → P (set a')) :
    Supp P (partImg T a set) := by
  unfold partImg
  apply Supp_sum
  intro a' _
  by_cases ha : inner ℂ (WeldedPath.ket a') (T (WeldedPath.ket a)) = 0
  · rw [ha, zero_smul]; exact Supp_zero P
  · exact Supp_smul _ (Supp_ket _ (h a' ha))

lemma ofBasis_ket {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] (f : X → Hil Y) (p : X) :
    ofBasis f (WeldedPath.ket p) = f p := by
  unfold ofBasis
  rw [ContinuousLinearMap.sum_apply]
  simp only [WeldedPath.ketBra, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [Finset.sum_eq_single p]
  · rw [inner_ket_left]; simp [WeldedPath.ket]
  · intro b _ hb
    rw [inner_ket_left]
    simp [WeldedPath.ket, PiLp.single_apply, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ p) h

/-! ### Records of edge databases -/

lemma addPair_apply {s : ℕ} (I : InjDb s) (x y : Fin s) (hx : I x = none)
    (hy : I.symm y = none) (u : Fin s) :
    (I.addPair x y) u = if u = x then some y else I u := by
  unfold InjDb.addPair
  rw [dif_pos ⟨hx, hy⟩]
  rfl

lemma addPair_symm_apply {s : ℕ} (I : InjDb s) (x y : Fin s) (hx : I x = none)
    (hy : I.symm y = none) (v : Fin s) :
    (I.addPair x y).symm v = if v = y then some x else I.symm v := by
  unfold InjDb.addPair
  rw [dif_pos ⟨hx, hy⟩]
  rfl

lemma addPair_of_not {s : ℕ} (I : InjDb s) (x y : Fin s) (h : ¬ (I x = none ∧ I.symm y = none)) :
    I.addPair x y = I := by
  unfold InjDb.addPair
  rw [dif_neg h]

lemma recs_addRec {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (b : PClass n l)
    (e f : ↥(G.classEdges l b.1))
    (h1 : C b (edgeIdx l G b e) = none) (h2 : (C b).symm (edgeIdx l G b f) = none) :
    recs (addRec C b e f) = insert (e.1, f.1) (recs C) := by
  ext ⟨a, c⟩
  simp only [recs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Finset.mem_insert, Prod.mk.injEq, Finset.mem_product]
  constructor
  · rintro ⟨b', ⟨i, j⟩, hij, hac⟩
    by_cases hb : b' = b
    · subst hb
      rw [addRec, Function.update_self, addPair_apply _ _ _ h1 h2] at hij
      split_ifs at hij with hi
      · left
        simp only [Option.some.injEq] at hij
        subst hi; subst hij
        simp only [Equiv.symm_apply_apply] at hac
        exact ⟨hac.1.symm, hac.2.symm⟩
      · right
        exact ⟨b', (i, j), hij, hac⟩
    · rw [addRec, Function.update_of_ne hb] at hij
      right
      exact ⟨b', (i, j), hij, hac⟩
  · rintro (⟨rfl, rfl⟩ | ⟨b', ⟨i, j⟩, hij, hac⟩)
    · refine ⟨b, (edgeIdx l G b e, edgeIdx l G b f), ?_, ?_⟩
      · rw [addRec, Function.update_self, addPair_apply _ _ _ h1 h2, if_pos rfl]
      · simp
    · refine ⟨b', (i, j), ?_, hac⟩
      by_cases hb : b' = b
      · subst hb
        rw [addRec, Function.update_self, addPair_apply _ _ _ h1 h2]
        have hi : i ≠ edgeIdx l G b' e := by
          rintro rfl
          rw [h1] at hij
          exact absurd hij (by simp)
        rw [if_neg hi]
        exact hij
      · rw [addRec, Function.update_of_ne hb]
        exact hij

lemma recs_sub_addRec {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (b : PClass n l)
    (e f : ↥(G.classEdges l b.1)) : recs C ⊆ recs (addRec C b e f) := by
  by_cases h : C b (edgeIdx l G b e) = none ∧ (C b).symm (edgeIdx l G b f) = none
  · rw [recs_addRec C b e f h.1 h.2]; exact Finset.subset_insert _ _
  · have : addRec C b e f = C := by
      unfold addRec
      rw [addPair_of_not _ _ _ h, Function.update_eq_self]
    rw [this]

lemma mem_recs_of {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (b : PClass n l)
    (e f : ↥(G.classEdges l b.1)) (h : C b (edgeIdx l G b e) = some (edgeIdx l G b f)) :
    (e.1, f.1) ∈ recs C := by
  simp only [recs, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_filter, Prod.mk.injEq, Finset.mem_product]
  exact ⟨b, (edgeIdx l G b e, edgeIdx l G b f), h, by simp⟩

/-! ### The fresh edge-compression operator keeps an untouched record -/

lemma pCF_sub_apply {X : Type*} [Fintype X] (ψ₁ ψ₂ x : Hil X) :
    (pCF ψ₁ ψ₂ - 1) x = (inner ℂ ψ₂ x - inner ℂ ψ₁ x) • ψ₁ + (inner ℂ ψ₁ x - inner ℂ ψ₂ x) • ψ₂ := by
  unfold pCF
  simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.add_apply,
    ContinuousLinearMap.one_apply, WeldedPath.ketBra, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  rw [sub_smul, sub_smul]
  abel

lemma plusFresh_Supp {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (C : EdgeDb l G)
    (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool) (θ : Edge × Edge)
    (hθ : θ ∈ recs C) : Supp (fun C' : EdgeDb l G => θ ∈ recs C') (plusFresh (L, C) b e dir) := by
  unfold plusFresh
  apply Supp_smul
  apply Supp_sum
  intro f _
  apply Supp_ket
  split_ifs
  · exact recs_sub_addRec C b e f hθ
  · exact recs_sub_addRec C b f e hθ

lemma pCfreshOp_Supp {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (dir : Bool) (C : EdgeDb l G) (θ : Edge × Edge)
    (hθ : θ ∈ recs C) (hne : if dir then θ.1 ≠ e.1 else θ.2 ≠ e.1) :
    Supp (fun C' : EdgeDb l G => θ ∈ recs C') (pCfreshOp L b e dir (WeldedPath.ket C)) := by
  classical
  unfold pCfreshOp
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.sum_apply]
  refine Supp_add (Supp_ket _ hθ) (Supp_sum _ _ ?_)
  intro C0 hC0
  rw [Finset.mem_filter] at hC0
  rw [pCF_sub_apply]
  by_cases h2 : C0 = C
  · subst h2
    exact Supp_add (Supp_smul _ (plusFresh_Supp L C0 b e dir θ hθ)) (Supp_smul _ (Supp_ket _ hθ))
  · have hin2 : inner ℂ (WeldedPath.ket C0) (WeldedPath.ket C) = 0 := by
      rw [inner_ket_left]; simp [WeldedPath.ket, PiLp.single_apply, h2]
    by_cases h1 : inner ℂ (plusFresh (L, C0) b e dir) (WeldedPath.ket C) = 0
    · rw [h1, hin2]; simp only [sub_zero, zero_smul, add_zero]; exact Supp_zero _
    · -- `C` is an extension of `C0` by one record at `e`
      have hex : ∃ f ∈ avail (L, C0) b dir,
          (if dir then addRec C0 b e f else addRec C0 b f e) = C := by
        by_contra hno
        push_neg at hno
        apply h1
        unfold plusFresh
        rw [inner_smul_left, sum_inner]
        apply mul_eq_zero_of_right
        apply Finset.sum_eq_zero
        intro f hf
        have hne' := hno f hf
        rw [inner_ket_left]
        simp only [WeldedPath.ket, PiLp.single_apply]
        rw [if_neg hne']
      obtain ⟨f, hf, hfC⟩ := hex
      simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hf
      have hθ0 : θ ∈ recs C0 := by
        cases dir
        · simp only [Bool.false_eq_true, if_false] at hfC hne hC0
          rw [← hfC, recs_addRec C0 b f e hf.1 hC0.2.1, Finset.mem_insert] at hθ
          rcases hθ with h | h
          · exact absurd (by rw [h]) hne
          · exact h
        · simp only [if_true] at hfC hne hC0
          rw [← hfC, recs_addRec C0 b e f hC0.2.1 hf.2.1, Finset.mem_insert] at hθ
          rcases hθ with h | h
          · exact absurd (by rw [h]) hne
          · exact h
      exact Supp_add (Supp_smul _ (plusFresh_Supp L C0 b e dir θ hθ0))
        (Supp_smul _ (Supp_ket _ hθ0))

/-! ### Welded-graph facts used for the record `ρ` -/

lemma eAlpha_spec (G : WeldedInstance n) (v : ℕ) (α : Fin 3) (e : Edge)
    (h : G.eAlpha v α = some e) : e ∈ G.edges ∧ G.color e = α ∧ e.Incident n v := by
  unfold eAlpha at h
  split_ifs at h with h'
  cases h
  exact Classical.choose_spec h'

lemma color_of_wld {l : ℕ} (G : WeldedInstance n) (α : Fin 3) (e : Edge)
    (he : e ∈ G.classEdges l (.wld α)) : G.color e = α := by
  unfold classEdges at he
  rw [Finset.mem_filter] at he
  obtain ⟨_, hb⟩ := he
  cases e with
  | tree v =>
    simp only [bEdge] at hb
    split_ifs at hb <;> simp at hb
  | weld u w =>
    simp only [bEdge, Option.some.injEq, EdgeClass.wld.injEq] at hb
    exact hb

lemma permData_edge {l : ℕ} (G : WeldedInstance n) (v : ℕ) (α : Fin 3) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (t : Bool) (h : permData l G v α = some ⟨b, e, t⟩) :
    G.eAlpha v α = some e.1 := by
  unfold permData at h
  split_ifs at h with hv
  rcases he : G.eAlpha v α with _ | e0
  · rw [he] at h; simp at h
  · rw [he] at h
    simp only at h
    split_ifs at h with h'
    simp only [Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨hb, hrest⟩ := h
    subst hb
    simp only [heq_eq_eq, Prod.mk.injEq] at hrest
    rw [← hrest.1]

lemma recs_addRec_sub {l : ℕ} {G : WeldedInstance n} (C : EdgeDb l G) (b : PClass n l)
    (e f : ↥(G.classEdges l b.1)) : recs (addRec C b e f) ⊆ insert (e.1, f.1) (recs C) := by
  by_cases h : C b (edgeIdx l G b e) = none ∧ (C b).symm (edgeIdx l G b f) = none
  · rw [recs_addRec C b e f h.1 h.2]
  · have : addRec C b e f = C := by
      unfold addRec
      rw [addPair_of_not _ _ _ h, Function.update_eq_self]
    rw [this]; exact Finset.subset_insert _ _

lemma rho_classes {l : ℕ} {G : WeldedInstance n} (ρ : Fin 3 × Edge × Edge)
    (hρ : ρ ∈ weldRecords l G) :
    ρ.2.1 ∈ G.classEdges l (.wld ρ.1) ∧ ρ.2.2 ∈ G.classEdges l (.wld ρ.1) := by
  unfold weldRecords at hρ
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image,
    Finset.mem_product] at hρ
  obtain ⟨α, ⟨e₀, f₀⟩, ⟨he₀, hf₀⟩, hρeq⟩ := hρ
  rw [← hρeq]
  exact ⟨he₀, hf₀⟩

/-! ### Operators through basis states -/

lemma vec_expand {X : Type*} [Fintype X] [DecidableEq X] (v : Hil X) :
    v = ∑ x : X, (v x) • WeldedPath.ket x := by
  ext y
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WeldedPath.ket, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma clm_ext_ket {X Y : Type*} [Fintype X] [DecidableEq X] (S T : Hil X →L[ℂ] Hil Y)
    (h : ∀ x, S (WeldedPath.ket x) = T (WeldedPath.ket x)) : S = T := by
  ext1 v
  rw [vec_expand v, map_sum, map_sum]
  simp only [map_smul, h]

lemma sum_smul_ket_apply {X : Type*} [Fintype X] [DecidableEq X] (c : X → ℂ) (y : X) :
    (∑ x : X, c x • WeldedPath.ket x) y = c y := by
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WeldedPath.ket, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, PiLp.single_apply]
  rw [Finset.sum_eq_single y]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma diagProj_apply {X : Type*} [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P]
    (v : Hil X) (y : X) : (diagProj P v) y = if P y then v y else 0 := by
  unfold diagProj
  rw [ContinuousLinearMap.sum_apply]
  simp only [WeldedPath.ketBra, ContinuousLinearMap.smulRight_apply, innerSL_apply_apply]
  rw [WithLp.ofLp_sum, Finset.sum_apply]
  simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WeldedPath.ket,
    EuclideanSpace.inner_single_left, map_one, one_mul, PiLp.single_apply]
  by_cases hy : P y
  · rw [if_pos hy, Finset.sum_eq_single y]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hy⟩) h
  · rw [if_neg hy]
    apply Finset.sum_eq_zero
    intro b hb
    have hb' : b ≠ y := by
      rintro rfl; exact hy (Finset.mem_filter.mp hb).2
    simp [Ne.symm hb']

lemma diagProj_ket {X : Type*} [Fintype X] [DecidableEq X] (P : X → Prop) [DecidablePred P]
    (x : X) : diagProj P (WeldedPath.ket x) = if P x then WeldedPath.ket x else 0 := by
  ext y
  rw [diagProj_apply]
  by_cases hx : P x
  · rw [if_pos hx]
    by_cases hy : P y
    · rw [if_pos hy]
    · rw [if_neg hy]
      have : y ≠ x := fun h => hy (h ▸ hx)
      simp [WeldedPath.ket, PiLp.single_apply, this]
  · rw [if_neg hx]
    by_cases hy : P y
    · rw [if_pos hy]
      have : y ≠ x := fun h => hx (h ▸ hy)
      simp [WeldedPath.ket, PiLp.single_apply, this]
    · rw [if_neg hy]; rfl

/-! ### Steps that do not touch the edge database -/

lemma liftOracle_keep {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W]
    (O : Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G))
    (hO : ∀ q I, Supp (fun a' : QReg n × Db l G => a'.2.2 = I.2) (O (WeldedPath.ket (q, I))))
    (x : (QReg n × W) × Db l G) :
    Supp (fun y : (QReg n × W) × Db l G => y.2.2 = x.2.2) (liftOracle O (WeldedPath.ket x)) := by
  unfold liftOracle
  rw [ofBasis_ket]
  apply partImg_Supp
  intro a' ha'
  by_contra hn
  apply ha'
  rw [inner_ket_left]
  exact hO x.1.1 x.2 a' hn

lemma pCinvLab_keep {l : ℕ} {G : WeldedInstance n} (q : QReg n) (I : Db l G) :
    Supp (fun a' : QReg n × Db l G => a'.2.2 = I.2) (pCinvLab l G (WeldedPath.ket (q, I))) := by
  unfold pCinvLab
  rw [ofBasis_ket]
  simp only
  split
  · exact partImg_Supp _ _ _ (fun a' _ => rfl)
  · exact Supp_ket _ rfl

lemma pCforLab_keep {l : ℕ} {G : WeldedInstance n} (q : QReg n) (I : Db l G) :
    Supp (fun a' : QReg n × Db l G => a'.2.2 = I.2) (pCforLab l G (WeldedPath.ket (q, I))) := by
  unfold pCforLab
  rw [ofBasis_ket]
  simp only
  split
  · exact Supp_ket _ rfl
  · split_ifs
    · exact Supp_ket _ rfl
    · split
      · exact partImg_Supp _ _ _ (fun a' _ => rfl)
      · exact Supp_ket _ rfl

lemma xorP_keep {l : ℕ} {G : WeldedInstance n} (q : QReg n) (I : Db l G) :
    Supp (fun a' : QReg n × Db l G => a'.2.2 = I.2) (xorP l G (WeldedPath.ket (q, I))) := by
  unfold xorP
  rw [ofBasis_ket]
  simp only
  split
  · exact Supp_ket _ rfl
  · exact Supp_ket _ rfl

lemma one_keep {l : ℕ} {G : WeldedInstance n} (q : QReg n) (I : Db l G) :
    Supp (fun a' : QReg n × Db l G => a'.2.2 = I.2)
      ((1 : Hil (QReg n × Db l G) →L[ℂ] Hil (QReg n × Db l G)) (WeldedPath.ket (q, I))) := by
  rw [ContinuousLinearMap.one_apply]
  exact Supp_ket _ rfl

lemma liftAlgU_keep {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W]
    (U : Matrix (QReg n × W) (QReg n × W) ℂ) (x : (QReg n × W) × Db l G) :
    Supp (fun y : (QReg n × W) × Db l G => y.2.2 = x.2.2) (liftAlgU U (WeldedPath.ket x)) := by
  unfold liftAlgU
  rw [ofBasis_ket]
  have := ketTensor_Supp (Q := fun I : Db l G => I = x.2) (act U (WeldedPath.ket x.1))
    (WeldedPath.ket x.2) (Supp_ket _ rfl)
  intro y hy
  apply this y
  intro h
  apply hy
  show y.2.2 = x.2.2
  have h' : y.2 = x.2 := h
  rw [h']

/-! ### The fresh edge step: which records can appear -/

lemma plusFresh_supp2 {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (C0 : EdgeDb l G)
    (b : PClass n l) (e : ↥(G.classEdges l b.1)) (dir : Bool)
    (hfree : if dir then C0 b (edgeIdx l G b e) = none else (C0 b).symm (edgeIdx l G b e) = none)
    (θ : Edge × Edge) (R : Finset (Edge × Edge)) (hR : recs C0 ⊆ R) :
    Supp (fun C' : EdgeDb l G => θ ∈ recs C' → θ ∉ R →
      (if dir then θ.1 = e.1 else θ.2 = e.1) ∧ recs C' = insert θ (R ∩ recs C'))
      (plusFresh (L, C0) b e dir) := by
  unfold plusFresh
  apply Supp_smul
  apply Supp_sum
  intro f hf
  simp only [avail, Finset.mem_filter, Finset.mem_univ, true_and] at hf
  apply Supp_ket
  intro h1 h2
  have hfin : ∀ (C' : EdgeDb l G) (θ' : Edge × Edge), recs C' = insert θ' (recs C0) →
      θ ∈ recs C' → θ ∉ R → θ = θ' ∧ recs C' = insert θ (R ∩ recs C') := by
    intro C' θ' hC' h1 h2
    rw [hC', Finset.mem_insert] at h1
    have hθ : θ = θ' := by
      rcases h1 with h | h
      · exact h
      · exact absurd (hR h) h2
    refine ⟨hθ, ?_⟩
    apply Finset.Subset.antisymm
    · rw [hC', ← hθ]
      apply Finset.insert_subset_insert
      intro r hr
      rw [Finset.mem_inter]
      exact ⟨hR hr, Finset.mem_insert_of_mem hr⟩
    · apply Finset.insert_subset
      · rw [hC', ← hθ]; exact Finset.mem_insert_self _ _
      · exact Finset.inter_subset_right
  cases dir
  · simp only [Bool.false_eq_true, if_false] at hfree h1 ⊢
    obtain ⟨hθ, hrec⟩ := hfin _ _ (recs_addRec C0 b f e hf.1 hfree) h1 h2
    exact ⟨by rw [hθ], hrec⟩
  · simp only [if_true] at hfree h1 ⊢
    obtain ⟨hθ, hrec⟩ := hfin _ _ (recs_addRec C0 b e f hfree hf.2.1) h1 h2
    exact ⟨by rw [hθ], hrec⟩

lemma pCfreshOp_supp2 {l : ℕ} {G : WeldedInstance n} (L : LabelDb n) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (dir : Bool) (C : EdgeDb l G) (θ : Edge × Edge) :
    Supp (fun C' : EdgeDb l G => θ ∈ recs C' → θ ∉ recs C →
      (if dir then θ.1 = e.1 else θ.2 = e.1) ∧ recs C' = insert θ (recs C ∩ recs C'))
      (pCfreshOp L b e dir (WeldedPath.ket C)) := by
  classical
  unfold pCfreshOp
  rw [ContinuousLinearMap.add_apply, ContinuousLinearMap.one_apply,
    ContinuousLinearMap.sum_apply]
  refine Supp_add (Supp_ket _ (fun h1 h2 => absurd h1 h2)) (Supp_sum _ _ ?_)
  intro C0 hC0
  rw [Finset.mem_filter] at hC0
  rw [pCF_sub_apply]
  by_cases h2 : C0 = C
  · subst h2
    exact Supp_add (Supp_smul _ (plusFresh_supp2 L C0 b e dir hC0.2.1 θ _ (le_refl _)))
      (Supp_smul _ (Supp_ket _ (fun h1 h2 => absurd h1 h2)))
  · have hin2 : inner ℂ (WeldedPath.ket C0) (WeldedPath.ket C) = 0 := by
      rw [inner_ket_left]; simp [WeldedPath.ket, PiLp.single_apply, h2]
    by_cases h1 : inner ℂ (plusFresh (L, C0) b e dir) (WeldedPath.ket C) = 0
    · rw [h1, hin2]; simp only [sub_zero, zero_smul, add_zero]; exact Supp_zero _
    · have hex : ∃ f ∈ avail (L, C0) b dir,
          (if dir then addRec C0 b e f else addRec C0 b f e) = C := by
        by_contra hno
        push_neg at hno
        apply h1
        unfold plusFresh
        rw [inner_smul_left, sum_inner]
        apply mul_eq_zero_of_right
        apply Finset.sum_eq_zero
        intro f hf
        have hne' := hno f hf
        rw [inner_ket_left]
        simp only [WeldedPath.ket, PiLp.single_apply]
        rw [if_neg hne']
      obtain ⟨f, _, hfC⟩ := hex
      have hsub : recs C0 ⊆ recs C := by
        rw [← hfC]
        split_ifs
        · exact recs_sub_addRec C0 b e f
        · exact recs_sub_addRec C0 b f e
      exact Supp_add (Supp_smul _ (plusFresh_supp2 L C0 b e dir hC0.2.1 θ _ hsub))
        (Supp_smul _ (Supp_ket _ (fun h1 h2 => absurd (hsub h1) h2)))

lemma permData_spec {l : ℕ} (G : WeldedInstance n) (v : ℕ) (α : Fin 3) (b : PClass n l)
    (e : ↥(G.classEdges l b.1)) (t : Bool) (h : permData l G v α = some ⟨b, e, t⟩) :
    G.eAlpha v α = some e.1 ∧ t = decide (v = e.1.tail) ∧ (v = e.1.tail ∨ v = e.1.head n) := by
  unfold permData at h
  split_ifs at h with hv
  rcases he : G.eAlpha v α with _ | e0
  · rw [he] at h; simp at h
  · rw [he] at h
    simp only at h
    split_ifs at h with h'
    simp only [Option.some.injEq, Sigma.mk.injEq] at h
    obtain ⟨hb, hrest⟩ := h
    subst hb
    simp only [heq_eq_eq, Prod.mk.injEq] at hrest
    obtain ⟨he', ht⟩ := hrest
    subst he'
    obtain ⟨_, _, _, hinc⟩ := h'.2
    exact ⟨rfl, ht.symm, hinc⟩

lemma pCedgFresh_rel {l : ℕ} {G : WeldedInstance n} (θ : Edge × Edge) (q : QReg n) (I : Db l G) :
    Supp (fun a' : QReg n × Db l G => a'.1 = q ∧ a'.2.1 = I.1 ∧
      (θ ∈ recs a'.2.2 → θ ∉ recs I.2 → ∃ (v : ℕ) (b : PClass n l) (e : ↥(G.classEdges l b.1))
        (t : Bool), invL I.1 (bitsToNat q.1.1) = some v ∧ permData l G v q.1.2 = some ⟨b, e, t⟩ ∧
        (if t then θ.1 = e.1 else θ.2 = e.1) ∧ recs a'.2.2 = insert θ (recs I.2 ∩ recs a'.2.2)))
      (pCedgFresh l G (WeldedPath.ket (q, I))) := by
  unfold pCedgFresh
  rw [ofBasis_ket]
  simp only
  split_ifs with hx
  · exact Supp_ket _ ⟨rfl, rfl, fun h1 h2 => absurd h1 h2⟩
  · rcases h1 : invL I.1 (bitsToNat q.1.1) with _ | v
    · simp only [h1]; exact Supp_ket _ ⟨rfl, rfl, fun h1 h2 => absurd h1 h2⟩
    · simp only [h1]
      rcases h2 : permData l G v q.1.2 with _ | ⟨b, e, t⟩
      · simp only [h2]; exact Supp_ket _ ⟨rfl, rfl, fun h1 h2 => absurd h1 h2⟩
      · simp only [h2]
        apply partImg_Supp
        intro C' hC'
        have key : θ ∈ recs C' → θ ∉ recs I.2 →
            (if t then θ.1 = e.1 else θ.2 = e.1) ∧ recs C' = insert θ (recs I.2 ∩ recs C') := by
          by_contra hn
          apply hC'
          rw [inner_ket_left]
          exact pCfreshOp_supp2 I.1 b e t I.2 θ C' hn
        exact ⟨rfl, rfl, fun h1' h2' => ⟨v, b, e, t, rfl, h2, (key h1' h2').1, (key h1' h2').2⟩⟩

lemma wld_weld {l : ℕ} (G : WeldedInstance n) (α : Fin 3) (e : Edge)
    (he : e ∈ G.classEdges l (.wld α)) : ∃ u w, e = Edge.weld u w ∧ (u, w) ∈ G.weld := by
  unfold classEdges at he
  rw [Finset.mem_filter] at he
  obtain ⟨hmem, hb⟩ := he
  cases e with
  | tree v =>
    simp only [bEdge] at hb
    split_ifs at hb <;> simp at hb
  | weld u w =>
    refine ⟨u, w, rfl, ?_⟩
    unfold WeldedInstance.edges at hmem
    rw [Finset.mem_union] at hmem
    rcases hmem with h | h
    · unfold treeEdges at h
      rw [Finset.mem_image] at h
      obtain ⟨_, _, h'⟩ := h
      exact absurd h' (by simp)
    · unfold weldEdges at h
      rw [Finset.mem_image] at h
      obtain ⟨p, hp, h'⟩ := h
      simp only [Edge.weld.injEq] at h'
      rw [← h'.1, ← h'.2]
      exact hp

lemma tail_ne_head {l : ℕ} (G : WeldedInstance n) (hW : G.IsWeld) (ρ : Fin 3 × Edge × Edge)
    (hρ : ρ ∈ weldRecords l G) : ρ.2.1.tail ≠ ρ.2.2.head n := by
  obtain ⟨h1, h2⟩ := rho_classes ρ hρ
  obtain ⟨u, w, hew, huw⟩ := wld_weld G ρ.1 _ h1
  obtain ⟨u', w', hew', huw'⟩ := wld_weld G ρ.1 _ h2
  rw [hew, hew']
  simp only [Edge.tail, Edge.head]
  intro h
  have c1 := (hW.1 _ huw).2.1
  have c2 := (hW.1 _ huw').2.2.2
  simp only at c1 c2
  rw [h] at c1
  omega

lemma edge_step_DC {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W]
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords l G) (x : (QReg n × W) × Db l G) :
    Supp (fun y : (QReg n × W) × Db l G => (ρ.2.1, ρ.2.2) ∉ recs x.2.2 →
      (ρ.2.1, ρ.2.2) ∈ recs y.2.2 → DirCond l G ρ true x y ∨ DirCond l G ρ false x y)
      (liftOracle (pCedgFresh l G) (WeldedPath.ket x)) := by
  have hcl := rho_classes ρ hρ
  have hce := color_of_wld G ρ.1 ρ.2.1 hcl.1
  have hcf := color_of_wld G ρ.1 ρ.2.2 hcl.2
  unfold liftOracle
  rw [ofBasis_ket]
  apply partImg_Supp
  intro a' ha'
  have E := fun hn => ha' (by rw [inner_ket_left]; exact pCedgFresh_rel (ρ.2.1, ρ.2.2) x.1.1 x.2 a' hn)
  have E' := not_not.mp E
  obtain ⟨E1, E2, E3⟩ := E'
  intro hPx hPy
  obtain ⟨v, b, e, t, hinv, hperm, hθe, hrecs⟩ := E3 hPy hPx
  obtain ⟨heα, ht, hinc⟩ := permData_spec G v _ b e t hperm
  have hcol := (eAlpha_spec G v _ e.1 heα).2.1
  have hx1 : x.1 = (a'.1, x.1.2) := by rw [E1]
  cases t
  · right
    simp only [Bool.false_eq_true, if_false] at hθe
    have hv : v = e.1.head n := by
      rcases hinc with h | h
      · exact absurd h (by simpa using ht)
      · exact h
    refine ⟨hx1, E2.symm, hPx, hPy, hrecs, ?_, ?_⟩
    · show x.1.1.1.2 = ρ.1
      rw [← hcol, ← hθe, hcf]
    · show invL x.2.1 (bitsToNat x.1.1.1.1) = some (if false = true then ρ.2.1.tail else ρ.2.2.head n)
      rw [hinv, hv, hθe]
      simp
  · left
    simp only [if_true] at hθe
    have hv : v = e.1.tail := by simpa using ht
    refine ⟨hx1, E2.symm, hPx, hPy, hrecs, ?_, ?_⟩
    · show x.1.1.1.2 = ρ.1
      rw [← hcol, ← hθe, hce]
    · show invL x.2.1 (bitsToNat x.1.1.1.1) = some (if true = true then ρ.2.1.tail else ρ.2.2.head n)
      rw [hinv, hv, hθe]
      simp

open Classical in
lemma Adir_apply {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W] {q : ℕ}
    (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q)
    (ρ : Fin 3 × Edge × Edge) (σ : Bool) (t : ℕ) (x y : (QReg n × W) × Db l G) :
    (Adir l G A ρ σ t (WeldedPath.ket x)) y =
      if 1 ≤ t ∧ ((t - 1) % 8 = 2 ∨ (t - 1) % 8 = 6) then
        (if DirCond l G ρ σ x y then (stepV l G A t (WeldedPath.ket x)) y else 0) else 0 := by
  unfold Adir
  split_ifs with h1 h2
  · rw [ofBasis_ket, sum_smul_ket_apply, if_pos h2, inner_ket_left]
  · rw [ofBasis_ket, sum_smul_ket_apply, if_neg h2]
  · simp

lemma stepV_keep {l : ℕ} {G : WeldedInstance n} {W : Type} [Fintype W] [DecidableEq W] {q : ℕ}
    (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (t : ℕ) (ht : 1 ≤ t)
    (hne : ¬ ((t - 1) % 8 = 2 ∨ (t - 1) % 8 = 6)) (x : (QReg n × W) × Db l G) :
    Supp (fun y : (QReg n × W) × Db l G => y.2.2 = x.2.2) (stepV l G A t (WeldedPath.ket x)) := by
  unfold stepV
  rw [if_neg (by omega)]
  split_ifs with h0 h1
  · exact liftAlgU_keep _ x
  · rw [ContinuousLinearMap.one_apply]; exact Supp_ket _ rfl
  · apply liftOracle_keep
    intro q' I
    unfold freshPrim
    split_ifs
    · exact pCinvLab_keep q' I
    · exact pCforLab_keep q' I
    · exact xorP_keep q' I
    · exact one_keep q' I

end WTH412

open WeldedTreeHard

open WTH412 in
/-- **Observation 4.12** (Miloschewsky–Podder, arXiv:2609.20651v1, Observation 4.12, p. 28). For any `t ∈ [T]` and
weld `ρ`, `Π_ρ V_t Π^⊥_ρ = A^→_{ρ,t} + A^←_{ρ,t}`.

**Formalization Note.** `Π^⊥_ρ = 1 − Π_ρ`; for any `q`-query algorithm (`q ≥ 1`) with `c̃pWT` and its step
decomposition, `T = 8q + 1`; `n ≥ 16` even, `l = n/2`. -/
theorem solution (n : ℕ) (hn : Even n) (h16 : 16 ≤ n) (G : WeldedInstance n) (hG : G.IsValid)
    (W : Type) [Fintype W] [DecidableEq W] (q : ℕ) (hq : 1 ≤ q) (A : QueryAlg (Qubits (2 * n + 1) × Fin 3) (Qubits (2 * n + 1)) W q) (t : ℕ) (ht1 : 1 ≤ t) (htT : t ≤ numSteps q)
    (ρ : Fin 3 × Edge × Edge) (hρ : ρ ∈ weldRecords (n / 2) G) :
    (projRho (n / 2) G W ρ).comp ((stepV (n / 2) G A t).comp (1 - projRho (n / 2) G W ρ)) =
      Adir (n / 2) G A ρ true t + Adir (n / 2) G A ρ false t := by
  classical
  apply clm_ext_ket
  intro x
  ext y
  have hproj : ∀ v, projRho (n / 2) G W ρ v =
      diagProj (fun p : (QReg n × W) × Db (n / 2) G => (ρ.2.1, ρ.2.2) ∈ recs p.2.2) v :=
    fun v => rfl
  rw [ContinuousLinearMap.add_apply, PiLp.add_apply, Adir_apply, Adir_apply]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.sub_apply, ContinuousLinearMap.one_apply]
  rw [hproj, hproj, diagProj_ket, diagProj_apply]
  by_cases hPx : (ρ.2.1, ρ.2.2) ∈ recs x.2.2
  · rw [if_pos hPx, sub_self, map_zero]
    have hDC : ∀ σ, ¬ DirCond (n / 2) G ρ σ x y := fun σ h => h.2.2.1 hPx
    simp [hDC]
  · rw [if_neg hPx, sub_zero]
    by_cases hedge : 1 ≤ t ∧ ((t - 1) % 8 = 2 ∨ (t - 1) % 8 = 6)
    · rw [if_pos hedge, if_pos hedge]
      have hV : stepV (n / 2) G A t = liftOracle (pCedgFresh (n / 2) G) := by
        unfold stepV
        rw [if_neg (by omega), if_neg (by omega)]
        unfold freshPrim
        rw [if_neg (by omega), if_pos hedge.2]
      rw [hV]
      have hsupp := edge_step_DC ρ hρ x y
      have hexcl : ¬ (DirCond (n / 2) G ρ true x y ∧ DirCond (n / 2) G ρ false x y) := by
        rintro ⟨h1, h2⟩
        have e1 := h1.2.2.2.2.2.2
        have e2 := h2.2.2.2.2.2.2
        rw [e1] at e2
        simp only [if_true, Bool.false_eq_true, if_false, Option.some.injEq] at e2
        exact tail_ne_head G hG.1 ρ hρ e2
      by_cases hPy : (ρ.2.1, ρ.2.2) ∈ recs y.2.2
      · rw [if_pos hPy]
        by_cases hv : (liftOracle (pCedgFresh (n / 2) G) (WeldedPath.ket x)) y = 0
        · rw [hv]; simp
        · have hor : DirCond (n / 2) G ρ true x y ∨ DirCond (n / 2) G ρ false x y := by
            by_contra hn
            exact hv (hsupp (fun h => hn (h hPx hPy)))
          rcases hor with h | h
          · rw [if_pos h, if_neg (fun h' => hexcl ⟨h, h'⟩), add_zero]
          · rw [if_neg (fun h' => hexcl ⟨h', h⟩), if_pos h, zero_add]
      · rw [if_neg hPy]
        have hDC : ∀ σ, ¬ DirCond (n / 2) G ρ σ x y := fun σ h => hPy h.2.2.2.1
        simp [hDC]
    · rw [if_neg hedge, if_neg hedge, add_zero]
      have hne : ¬ ((t - 1) % 8 = 2 ∨ (t - 1) % 8 = 6) := fun h => hedge ⟨ht1, h⟩
      have hkeep := stepV_keep A t ht1 hne x y
      by_cases hPy : (ρ.2.1, ρ.2.2) ∈ recs y.2.2
      · rw [if_pos hPy]
        apply hkeep
        intro h
        rw [h] at hPy
        exact hPx hPy
      · rw [if_neg hPy]
