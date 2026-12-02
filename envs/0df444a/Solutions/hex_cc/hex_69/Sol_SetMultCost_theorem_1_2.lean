-- Prove2me | solution 1 for SetMultCost.theorem_1_2
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T01:50:21.176882+00:00
-- url     : https://prove2.me/submissions/d0550e80-f88a-4c25-8400-3544650d8785
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Definitions.hex_16.hex_7a.Def_SetMultCost_Circuit
import Definitions.hex_92.hex_95.Def_SetMultCost_Circuit_HasProductDepthLE
import Definitions.hex_82.hex_29.Def_SetMultCost_IsSetMultilinearOn
import Definitions.hex_8d.hex_49.Def_SetMultCost_imm
import Definitions.hex_f7.hex_2a.Def_SetMultCost_fibF
import Theorems.hex_b1.hex_31.Thm_SetMultCost_proof_theorem_1_2_bound
universe u

section
/-! Progress notes (q597 Theorem 1.2). STATUS: all three clauses proved, no sorry (2026-12-02).
Plan: clause 1 by induction on matrix lists; clause 2 by an abstract DAG on
`Fin (d+1) ×ₗ Fin 3 ×ₗ Fin n ×ₗ Fin n` ordered lexicographically; clause 3 by reduction to the
sibling bound with `c = min (c₁/2) (1/X0)`, `X0 = max 200 (2KC/c₁) (3R)`; case `x := d^{1/R}/p² < X0`
uses `size ≥ n`; case `x ≥ X0` uses `M = ⌈d^{1/R}⌉`.
-/


namespace SetMultCost
namespace Dev
namespace Part1

variable {σ ι F : Type*} [CommRing F] [DecidableEq ι] [DecidableEq σ]

lemma sm_zero (part : σ → ι) (T : Finset ι) : IsSetMultilinearOn part T (0 : MvPolynomial σ F) := by
  intro m hm; simp at hm

lemma sm_one (part : σ → ι) : IsSetMultilinearOn part (∅ : Finset ι) (1 : MvPolynomial σ F) := by
  intro m hm i
  have h0 : m = 0 := by
    rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_one] at hm
    by_contra h
    exact hm (if_neg (Ne.symm h))
  subst h0; simp

lemma sm_X [Nontrivial F] (part : σ → ι) (x : σ) :
    IsSetMultilinearOn part ({part x} : Finset ι) (MvPolynomial.X x : MvPolynomial σ F) := by
  intro m hm i
  classical
  have h1 : m = Finsupp.single x 1 := by
    have := MvPolynomial.support_X (R := F) (n := x)
    rw [this] at hm
    simpa using hm
  subst h1
  simp [Finsupp.sum_single_index, eq_comm]

lemma sm_add {part : σ → ι} {T : Finset ι} {P Q : MvPolynomial σ F}
    (hP : IsSetMultilinearOn part T P) (hQ : IsSetMultilinearOn part T Q) :
    IsSetMultilinearOn part T (P + Q) := by
  intro m hm
  classical
  have := MvPolynomial.support_add hm
  rcases Finset.mem_union.1 this with h | h
  · exact hP m h
  · exact hQ m h

lemma sm_sum {part : σ → ι} {T : Finset ι} {κ : Type*} (s : Finset κ) (f : κ → MvPolynomial σ F)
    (h : ∀ k ∈ s, IsSetMultilinearOn part T (f k)) :
    IsSetMultilinearOn part T (∑ k ∈ s, f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using sm_zero part T
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact sm_add (h a (Finset.mem_insert_self _ _)) (ih fun k hk => h k (Finset.mem_insert_of_mem hk))

lemma sm_mul {part : σ → ι} {T1 T2 : Finset ι} {P Q : MvPolynomial σ F}
    (hd : Disjoint T1 T2) (hP : IsSetMultilinearOn part T1 P) (hQ : IsSetMultilinearOn part T2 Q) :
    IsSetMultilinearOn part (T1 ∪ T2) (P * Q) := by
  intro m hm i
  classical
  have := MvPolynomial.support_mul P Q hm
  rw [Finset.mem_add] at this
  obtain ⟨m1, h1, m2, h2, rfl⟩ := this
  rw [Finsupp.sum_add_index' (by intro x; simp) (by intro x e1 e2; split_ifs <;> simp)]
  have e1 := hP m1 h1 i
  have e2 := hQ m2 h2 i
  rw [e1, e2]
  by_cases hi1 : i ∈ T1
  · have : i ∉ T2 := Finset.disjoint_left.1 hd hi1
    simp [hi1, this]
  · by_cases hi2 : i ∈ T2 <;> simp [hi1, hi2]

lemma prod_sm (part : σ → ι) {n : ℕ} :
    ∀ (d : ℕ) (t : Fin d → ι), Function.Injective t →
    ∀ (g : Fin d → Matrix (Fin n) (Fin n) (MvPolynomial σ F)),
    (∀ i a b, IsSetMultilinearOn part {t i} (g i a b)) →
    ∀ a b, IsSetMultilinearOn part (Finset.univ.image t) ((List.ofFn g).prod a b) := by
  intro d
  induction d with
  | zero =>
    intro t _ g _ a b
    simp only [List.ofFn_zero, List.prod_nil, Finset.univ_eq_empty, Finset.image_empty]
    rw [Matrix.one_apply]
    split_ifs
    · exact sm_one part
    · exact sm_zero _ _
  | succ d ih =>
    intro t ht g hg a b
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    have himg : Finset.univ.image t = {t 0} ∪ Finset.univ.image (fun i : Fin d => t i.succ) := by
      ext x; simp [Fin.exists_fin_succ, eq_comm]
    rw [himg]
    apply sm_sum
    intro c _
    apply sm_mul _ (hg 0 a c)
    · exact ih (fun i => t i.succ) (fun i j h => Fin.succ_injective _ (ht h)) _
        (fun i => hg i.succ) c b
    · rw [Finset.disjoint_singleton_left]
      simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists]
      intro i h
      exact Fin.succ_ne_zero _ (ht h)

lemma prod_hom {n : ℕ} :
    ∀ (d : ℕ) (g : Fin d → Matrix (Fin n) (Fin n) (MvPolynomial σ F)),
    (∀ i a b, (g i a b).IsHomogeneous 1) →
    ∀ a b, ((List.ofFn g).prod a b).IsHomogeneous d := by
  intro d
  induction d with
  | zero =>
    intro g _ a b
    simp only [List.ofFn_zero, List.prod_nil]
    rw [Matrix.one_apply]
    split_ifs
    · exact MvPolynomial.isHomogeneous_one _ _
    · exact MvPolynomial.isHomogeneous_zero _ _ _
  | succ d ih =>
    intro g hg a b
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    apply MvPolynomial.IsHomogeneous.sum
    intro c _
    have := (hg 0 a c).mul (ih (fun i => g i.succ) (fun i => hg i.succ) c b)
    convert this using 1
    rw [Nat.add_comm]

end Part1

section Imm

variable (F : Type*) [CommRing F] (n d : ℕ)

lemma imm_eq (hn : 0 < n) :
    imm F n d = (List.ofFn fun i : Fin d =>
      (Matrix.of fun a b : Fin n => (MvPolynomial.X (i, a, b) : MvPolynomial (IMMVar n d) F))).prod
      ⟨0, hn⟩ ⟨0, hn⟩ := by
  unfold imm; rw [dif_pos hn]

lemma eval_imm (hn : 0 < n) (ev : IMMVar n d → F) :
    MvPolynomial.eval ev (imm F n d) =
      (List.ofFn fun i : Fin d => (Matrix.of fun a b : Fin n => ev (i, a, b))).prod
        ⟨0, hn⟩ ⟨0, hn⟩ := by
  rw [imm_eq F n d hn]
  have := congrArg (fun M : Matrix (Fin n) (Fin n) F => M ⟨0, hn⟩ ⟨0, hn⟩)
    (map_list_prod (RingHom.mapMatrix (MvPolynomial.eval ev) :
      Matrix (Fin n) (Fin n) (MvPolynomial (IMMVar n d) F) →+* Matrix (Fin n) (Fin n) F)
      (List.ofFn fun i : Fin d =>
      (Matrix.of fun a b : Fin n => (MvPolynomial.X (i, a, b) : MvPolynomial (IMMVar n d) F))))
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, List.map_ofFn] at this
  rw [this]
  have h2 : ((⇑(MvPolynomial.eval ev).mapMatrix ∘ fun i : Fin d =>
      (Matrix.of fun a b : Fin n => (MvPolynomial.X (i, a, b) : MvPolynomial (IMMVar n d) F)))) =
      fun i : Fin d => (Matrix.of fun a b : Fin n => ev (i, a, b)) := by
    funext i; ext a b; simp
  rw [h2]


/-- Assignment: `E_{zb}`, `E_{bz}`, identity, identity, ... -/
def evB {n d : ℕ} (F : Type*) [CommRing F] (z b : Fin n) : IMMVar n d → F := fun x =>
  if x.1.val = 0 then (if x.2.1 = z ∧ x.2.2 = b then 1 else 0)
  else if x.1.val = 1 then (if x.2.1 = b ∧ x.2.2 = z then 1 else 0)
  else (if x.2.1 = x.2.2 then 1 else 0)

lemma eval_evB (hn : 0 < n) (k : ℕ) (b : Fin n) :
    MvPolynomial.eval (evB F ⟨0, hn⟩ b) (imm F n (k + 2)) = 1 := by
  rw [eval_imm F n (k + 2) hn]
  simp only [List.ofFn_succ, List.prod_cons, evB]
  have h1 : ∀ i : Fin k, (Matrix.of fun a c : Fin n =>
      (if (i.succ.succ : Fin (k+2)).val = 0 then (if a = (⟨0, hn⟩ : Fin n) ∧ c = b then (1 : F) else 0)
      else if (i.succ.succ : Fin (k+2)).val = 1 then (if a = b ∧ c = (⟨0, hn⟩ : Fin n) then 1 else 0)
      else (if a = c then 1 else 0))) = 1 := by
    intro i
    ext a c
    simp [Matrix.one_apply, Fin.val_succ]
  simp only [h1, List.ofFn_const, List.prod_replicate, one_pow, mul_one]
  simp [Matrix.mul_apply]


lemma eval_evB_upd0 (hn : 0 < n) (k : ℕ) (b : Fin n) :
    MvPolynomial.eval (Function.update (evB F ⟨0, hn⟩ b) ((⟨0, by omega⟩ : Fin (k+2)), ⟨0, hn⟩, b) 0)
      (imm F n (k + 2)) = 0 := by
  rw [eval_imm F n (k + 2) hn]
  simp only [List.ofFn_succ, List.prod_cons]
  have : (Matrix.of fun a c : Fin n => Function.update (evB F (⟨0, hn⟩ : Fin n) b)
      ((⟨0, by omega⟩ : Fin (k+2)), (⟨0, hn⟩ : Fin n), b) 0 ((0 : Fin (k+2)), a, c)) = 0 := by
    ext a c
    by_cases h : a = ⟨0, hn⟩ ∧ c = b
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp only [Matrix.of_apply, Matrix.zero_apply]
      rw [Function.update_of_ne]
      · simp [evB]; tauto
      · intro h'; apply h; simp [Prod.ext_iff] at h'; exact ⟨h'.1, h'.2⟩
  rw [this]; simp

lemma eval_evB_upd1 (hn : 0 < n) (k : ℕ) (b : Fin n) :
    MvPolynomial.eval (Function.update (evB F ⟨0, hn⟩ b) ((⟨1, by omega⟩ : Fin (k+2)), b, ⟨0, hn⟩) 0)
      (imm F n (k + 2)) = 0 := by
  rw [eval_imm F n (k + 2) hn]
  simp only [List.ofFn_succ, List.prod_cons]
  have : (Matrix.of fun a c : Fin n => Function.update (evB F (⟨0, hn⟩ : Fin n) b)
      ((⟨1, by omega⟩ : Fin (k+2)), b, (⟨0, hn⟩ : Fin n)) 0 ((Fin.succ 0 : Fin (k+2)), a, c)) = 0 := by
    ext a c
    by_cases h : a = b ∧ c = ⟨0, hn⟩
    · obtain ⟨rfl, rfl⟩ := h; simp
    · simp only [Matrix.of_apply, Matrix.zero_apply]
      rw [Function.update_of_ne]
      · simp [evB]; tauto
      · intro h'; apply h; simp [Prod.ext_iff] at h'; exact ⟨h'.1, h'.2⟩
  rw [this]; simp


lemma imm_dep0 [Nontrivial F] (hn : 0 < n) (k : ℕ) (b : Fin n) :
    ∃ ev ev' : IMMVar n (k + 2) → F, (∀ y, y ≠ ((⟨0, by omega⟩ : Fin (k+2)), ⟨0, hn⟩, b) → ev y = ev' y) ∧
      MvPolynomial.eval ev (imm F n (k + 2)) ≠ MvPolynomial.eval ev' (imm F n (k + 2)) := by
  refine ⟨evB F ⟨0, hn⟩ b, Function.update (evB F ⟨0, hn⟩ b) ((⟨0, by omega⟩ : Fin (k+2)), ⟨0, hn⟩, b) 0,
    fun y hy => (Function.update_of_ne hy _ _).symm, ?_⟩
  rw [eval_evB F n hn k b, eval_evB_upd0 F n hn k b]
  exact one_ne_zero

lemma imm_dep1 [Nontrivial F] (hn : 0 < n) (k : ℕ) :
    ∃ ev ev' : IMMVar n (k + 2) → F,
      (∀ y, y ≠ ((⟨1, by omega⟩ : Fin (k+2)), ⟨0, hn⟩, ⟨0, hn⟩) → ev y = ev' y) ∧
      MvPolynomial.eval ev (imm F n (k + 2)) ≠ MvPolynomial.eval ev' (imm F n (k + 2)) := by
  refine ⟨evB F ⟨0, hn⟩ ⟨0, hn⟩, Function.update (evB F ⟨0, hn⟩ ⟨0, hn⟩) ((⟨1, by omega⟩ : Fin (k+2)), ⟨0, hn⟩, ⟨0, hn⟩) 0,
    fun y hy => (Function.update_of_ne hy _ _).symm, ?_⟩
  rw [eval_evB F n hn k _, eval_evB_upd1 F n hn k _]
  exact one_ne_zero

theorem clause1 [Nontrivial F] (hn : 1 ≤ n) (hd : 1 ≤ d) :
    IsSetMultilinearOn Prod.fst Finset.univ (imm F n d) ∧
      (imm F n d).IsHomogeneous d ∧ imm F n d ≠ 0 := by
  have hn' : 0 < n := hn
  refine ⟨?_, ?_, ?_⟩
  · rw [imm_eq F n d hn']
    have := Part1.prod_sm (Prod.fst : IMMVar n d → Fin d) (F := F) (n := n) d id
      Function.injective_id
      (fun i => Matrix.of fun a b : Fin n => (MvPolynomial.X (i, a, b) : MvPolynomial (IMMVar n d) F))
      (fun i a b => by simpa using Part1.sm_X (F := F) Prod.fst (i, a, b)) ⟨0, hn'⟩ ⟨0, hn'⟩
    simpa using this
  · rw [imm_eq F n d hn']
    exact Part1.prod_hom (F := F) d _ (fun i a b => by simpa using MvPolynomial.isHomogeneous_X F (i, a, b))
      _ _
  · intro h0
    have := eval_imm F n d hn' (fun x => if x.2.1 = x.2.2 then (1 : F) else 0)
    rw [h0, map_zero] at this
    have h1 : ∀ i : Fin d, (Matrix.of fun a c : Fin n =>
        (fun x : IMMVar n d => if x.2.1 = x.2.2 then (1 : F) else 0) (i, a, c)) = 1 := by
      intro i; ext a c; simp [Matrix.one_apply]
    simp only [h1, List.ofFn_const, List.prod_replicate, one_pow] at this
    simp at this

end Imm


namespace Build

variable {σ F : Type*} [CommRing F]

lemma nodeValue_var (Φ : Circuit σ F) (v : Fin Φ.numNodes) (x : σ) (h : Φ.gate v = .var x) :
    Φ.nodeValue v = MvPolynomial.X x := by
  rw [Circuit.nodeValue]; split <;> simp_all

lemma nodeValue_const (Φ : Circuit σ F) (v : Fin Φ.numNodes) (a : F) (h : Φ.gate v = .const a) :
    Φ.nodeValue v = MvPolynomial.C a := by
  rw [Circuit.nodeValue]; split <;> simp_all

lemma nodeValue_add (Φ : Circuit σ F) (v : Fin Φ.numNodes) (cs : List (Fin Φ.numNodes))
    (h : Φ.gate v = .add cs) : Φ.nodeValue v = (cs.map Φ.nodeValue).sum := by
  rw [Circuit.nodeValue]
  split <;> simp_all

lemma nodeValue_mul (Φ : Circuit σ F) (v : Fin Φ.numNodes) (cs : List (Fin Φ.numNodes))
    (h : Φ.gate v = .mul cs) : Φ.nodeValue v = (cs.map Φ.nodeValue).prod := by
  rw [Circuit.nodeValue]
  split <;> simp_all

def Gate.mapN {N M : Type*} (f : N → M) : Gate σ F N → Gate σ F M
  | .var x => .var x
  | .const a => .const a
  | .add cs => .add (cs.map f)
  | .mul cs => .mul (cs.map f)

lemma Gate.children_mapN {N M : Type*} (f : N → M) (g : Gate σ F N) :
    (Gate.mapN f g).children = g.children.map f := by
  cases g <;> simp [Gate.mapN, Gate.children]

section Dag

variable {α : Type*} [Fintype α] [LinearOrder α]

/-- A circuit from an abstract DAG on a finite linear order. -/
def ofDag (g : α → Gate σ F α) (hac : ∀ a, ∀ c ∈ (g a).children, c < a) (r : α) : Circuit σ F where
  numNodes := Fintype.card α
  gate v := Gate.mapN (monoEquivOfFin α rfl).symm (g (monoEquivOfFin α rfl v))
  acyclic v c hc := by
    rw [Gate.children_mapN] at hc
    obtain ⟨c', hc', rfl⟩ := List.mem_map.1 hc
    have := hac _ c' hc'
    have := (monoEquivOfFin α rfl).symm.strictMono this
    simpa using this
  root := (monoEquivOfFin α rfl).symm r

lemma ofDag_value (g : α → Gate σ F α) (hac : ∀ a, ∀ c ∈ (g a).children, c < a) (r : α)
    (f : α → MvPolynomial σ F)
    (hvar : ∀ a x, g a = .var x → f a = MvPolynomial.X x)
    (hconst : ∀ a y, g a = .const y → f a = MvPolynomial.C y)
    (hadd : ∀ a cs, g a = .add cs → f a = (cs.map f).sum)
    (hmul : ∀ a cs, g a = .mul cs → f a = (cs.map f).prod) :
    ∀ a, (ofDag g hac r).nodeValue ((monoEquivOfFin α rfl).symm a) = f a := by
  intro a
  induction a using WellFoundedLT.induction with
  | _ a ih =>
    have hg : (ofDag g hac r).gate ((monoEquivOfFin α rfl).symm a) =
        Gate.mapN (monoEquivOfFin α rfl).symm (g a) := by
      simp [ofDag]
    rcases hga : g a with x | y | cs | cs
    · rw [hga] at hg
      exact (nodeValue_var _ _ x hg).trans (hvar a x hga).symm
    · rw [hga] at hg
      exact (nodeValue_const _ _ y hg).trans (hconst a y hga).symm
    · rw [hga] at hg
      refine (nodeValue_add _ _ _ hg).trans ?_
      rw [hadd a cs hga]
      have e1 : List.map (ofDag g hac r).nodeValue (List.map (monoEquivOfFin α rfl).symm cs) =
          List.map f cs := by
        refine (List.map_map (g := (ofDag g hac r).nodeValue) (f := (monoEquivOfFin α rfl).symm)
          (l := cs)).trans (List.map_congr_left ?_)
        intro c hc
        exact ih c (hac a c (by rw [hga]; exact hc))
      exact congrArg List.sum e1
    · rw [hga] at hg
      refine (nodeValue_mul _ _ _ hg).trans ?_
      rw [hmul a cs hga]
      have e1 : List.map (ofDag g hac r).nodeValue (List.map (monoEquivOfFin α rfl).symm cs) =
          List.map f cs := by
        refine (List.map_map (g := (ofDag g hac r).nodeValue) (f := (monoEquivOfFin α rfl).symm)
          (l := cs)).trans (List.map_congr_left ?_)
        intro c hc
        exact ih c (hac a c (by rw [hga]; exact hc))
      exact congrArg List.prod e1

lemma ofDag_size (g : α → Gate σ F α) (hac : ∀ a, ∀ c ∈ (g a).children, c < a) (r : α) :
    (ofDag g hac r).size = ∑ a, (g a).children.length := by
  unfold Circuit.size
  have : ∀ v : Fin (ofDag g hac r).numNodes, ((ofDag g hac r).gate v).children.length =
      (g (monoEquivOfFin α rfl v)).children.length := by
    intro v
    exact (congrArg List.length (Gate.children_mapN (monoEquivOfFin α rfl).symm
      (g (monoEquivOfFin α rfl v)))).trans (List.length_map _)
  simp only [this]
  exact Equiv.sum_comp (monoEquivOfFin α rfl).toEquiv (fun a => (g a).children.length)

end Dag

end Build


namespace Circ

variable (F : Type*) [CommRing F] (n d : ℕ)

abbrev Nd := Fin (d + 1) ×ₗ Fin 3 ×ₗ Fin n ×ₗ Fin n

def mk (k : Fin (d + 1)) (t : Fin 3) (a b : Fin n) : Nd n d := toLex (k, toLex (t, toLex (a, b)))

variable {n d}

/-- The gate of each node: layer `k`, kind `t` (0 leaf, 1 vector node, 2 product node). -/
def gdag (z : Fin n) (x : Nd n d) : Gate (IMMVar n d) F (Nd n d) :=
  let k := (ofLex x).1
  let t := (ofLex (ofLex x).2).1
  let a := (ofLex (ofLex (ofLex x).2).2).1
  let b := (ofLex (ofLex (ofLex x).2).2).2
  if t.val = 0 then (if h : k.val < d then .var (⟨k.val, h⟩, a, b) else .const 0)
  else if t.val = 1 then
    (if h : k.val = 0 then .const (if z = a then 1 else 0)
     else .add (List.ofFn fun c : Fin n => mk n d ⟨k.val - 1, by omega⟩ 2 c a))
  else (if k.val < d then .mul [mk n d k 1 a z, mk n d k 0 a b] else .const 0)

lemma gdag_mk0 (z : Fin n) (k : Fin (d + 1)) (a b : Fin n) :
    gdag F z (mk n d k 0 a b) = if h : k.val < d then .var (⟨k.val, h⟩, a, b) else .const 0 := by
  rfl

lemma gdag_mk1 (z : Fin n) (k : Fin (d + 1)) (a b : Fin n) :
    gdag F z (mk n d k 1 a b) = if h : k.val = 0 then .const (if z = a then 1 else 0)
     else .add (List.ofFn fun c : Fin n => mk n d ⟨k.val - 1, by omega⟩ 2 c a) := by
  rfl

lemma gdag_mk2 (z : Fin n) (k : Fin (d + 1)) (a b : Fin n) :
    gdag F z (mk n d k 2 a b) = if k.val < d then .mul [mk n d k 1 a z, mk n d k 0 a b]
      else .const 0 := by
  rfl

lemma mk_cases (x : Nd n d) : ∃ k t a b, x = mk n d k t a b := ⟨_, _, _, _, rfl⟩

lemma gdag_acyclic (z : Fin n) (x : Nd n d) : ∀ c ∈ (gdag F z x).children, c < x := by
  obtain ⟨k, t, a, b, rfl⟩ := mk_cases x
  fin_cases t
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [gdag_mk0]; split_ifs <;> simp [Gate.children]
  · simp only [Fin.mk_one, Fin.isValue]
    rw [gdag_mk1]
    by_cases h : k.val = 0
    · rw [dif_pos h]; simp [Gate.children]
    · rw [dif_neg h]
      simp only [Gate.children, List.mem_ofFn', Set.mem_range, forall_exists_index]
      rintro c c' rfl
      simp only [mk, Prod.Lex.toLex_lt_toLex]
      left
      rw [Fin.lt_def]; show k.val - 1 < k.val; omega
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [gdag_mk2]
    split_ifs with h
    · simp only [Gate.children, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
      constructor <;> simp [mk, Prod.Lex.lt_iff]
    · simp [Gate.children]


section Vals
variable (n d)

noncomputable def Mx (i : Fin d) : Matrix (Fin n) (Fin n) (MvPolynomial (IMMVar n d) F) :=
  Matrix.of fun a b => MvPolynomial.X (i, a, b)

noncomputable def pm (k : ℕ) : Matrix (Fin n) (Fin n) (MvPolynomial (IMMVar n d) F) :=
  ((List.ofFn (Mx F n d)).take k).prod

lemma pm_zero : pm F n d 0 = 1 := by simp [pm]

lemma pm_succ (k : ℕ) (h : k < d) : pm F n d (k + 1) = pm F n d k * Mx F n d ⟨k, h⟩ := by
  unfold pm
  rw [List.take_add_one, List.prod_append]
  simp [List.getElem?_ofFn, h]

lemma pm_d : pm F n d d = (List.ofFn (Mx F n d)).prod := by
  unfold pm; rw [List.take_of_length_le]; simp

/-- The polynomial computed at each node. -/
noncomputable def ff (z : Fin n) (x : Nd n d) : MvPolynomial (IMMVar n d) F :=
  let k := (ofLex x).1
  let t := (ofLex (ofLex x).2).1
  let a := (ofLex (ofLex (ofLex x).2).2).1
  let b := (ofLex (ofLex (ofLex x).2).2).2
  if t.val = 0 then (if h : k.val < d then MvPolynomial.X (⟨k.val, h⟩, a, b) else 0)
  else if t.val = 1 then pm F n d k.val z a
  else (if h : k.val < d then pm F n d k.val z a * MvPolynomial.X (⟨k.val, h⟩, a, b) else 0)

lemma ff_mk0 (z : Fin n) (k : Fin (d + 1)) (a b : Fin n) :
    ff F n d z (mk n d k 0 a b) =
      if h : k.val < d then MvPolynomial.X (⟨k.val, h⟩, a, b) else 0 := rfl

lemma ff_mk1 (z : Fin n) (k : Fin (d + 1)) (a b : Fin n) :
    ff F n d z (mk n d k 1 a b) = pm F n d k.val z a := rfl

lemma ff_mk2 (z : Fin n) (k : Fin (d + 1)) (a b : Fin n) :
    ff F n d z (mk n d k 2 a b) =
      if h : k.val < d then pm F n d k.val z a * MvPolynomial.X (⟨k.val, h⟩, a, b) else 0 := rfl


lemma ff_var (z : Fin n) (x : Nd n d) (y : IMMVar n d) (h : gdag F z x = .var y) :
    ff F n d z x = MvPolynomial.X y := by
  obtain ⟨k, t, a, b, rfl⟩ := mk_cases x
  fin_cases t
  · simp only [Fin.zero_eta, Fin.isValue] at h ⊢
    rw [gdag_mk0] at h
    rw [ff_mk0]
    split_ifs at h with hk
    rw [dif_pos hk]; simp only [Gate.var.injEq] at h; rw [h]
  · simp only [Fin.mk_one, Fin.isValue] at h
    rw [gdag_mk1] at h
    split_ifs at h <;> simp at h
  · simp only [Fin.reduceFinMk, Fin.isValue] at h
    rw [gdag_mk2] at h
    split_ifs at h <;> simp at h

lemma ff_const (z : Fin n) (x : Nd n d) (y : F) (h : gdag F z x = .const y) :
    ff F n d z x = MvPolynomial.C y := by
  obtain ⟨k, t, a, b, rfl⟩ := mk_cases x
  fin_cases t
  · simp only [Fin.zero_eta, Fin.isValue] at h ⊢
    rw [gdag_mk0] at h
    rw [ff_mk0]
    split_ifs at h with hk
    simp only [Gate.const.injEq] at h; rw [dif_neg hk, ← h]; simp
  · simp only [Fin.mk_one, Fin.isValue] at h ⊢
    rw [gdag_mk1] at h
    rw [ff_mk1]
    by_cases hk : k.val = 0
    · rw [dif_pos hk] at h
      simp only [Gate.const.injEq] at h
      rw [← h, hk, pm_zero, Matrix.one_apply]
      split_ifs <;> simp
    · rw [dif_neg hk] at h; simp at h
  · simp only [Fin.reduceFinMk, Fin.isValue] at h ⊢
    rw [gdag_mk2] at h
    rw [ff_mk2]
    by_cases hk : k.val < d
    · rw [if_pos hk] at h; simp at h
    · rw [if_neg hk] at h
      simp only [Gate.const.injEq] at h
      rw [dif_neg hk, ← h]; simp

lemma ff_add (z : Fin n) (x : Nd n d) (cs : List (Nd n d)) (h : gdag F z x = .add cs) :
    ff F n d z x = (cs.map (ff F n d z)).sum := by
  obtain ⟨k, t, a, b, rfl⟩ := mk_cases x
  fin_cases t
  · simp only [Fin.zero_eta, Fin.isValue] at h
    rw [gdag_mk0] at h
    split_ifs at h <;> simp at h
  · simp only [Fin.mk_one, Fin.isValue] at h ⊢
    rw [gdag_mk1] at h
    rw [ff_mk1]
    by_cases hk : k.val = 0
    · rw [dif_pos hk] at h; simp at h
    · rw [dif_neg hk] at h
      simp only [Gate.add.injEq] at h
      subst h
      have hk' : k.val - 1 < d := by have := k.isLt; omega
      have e : pm F n d k.val = pm F n d ((k.val - 1) + 1) := congrArg (pm F n d) (by omega)
      rw [List.map_ofFn, List.sum_ofFn, e, pm_succ F n d _ hk', Matrix.mul_apply]
      apply Finset.sum_congr rfl
      intro c _
      simp only [Function.comp, ff_mk2, dif_pos hk']
      simp [Mx]
  · simp only [Fin.reduceFinMk, Fin.isValue] at h
    rw [gdag_mk2] at h
    split_ifs at h <;> simp at h

lemma ff_mul (z : Fin n) (x : Nd n d) (cs : List (Nd n d)) (h : gdag F z x = .mul cs) :
    ff F n d z x = (cs.map (ff F n d z)).prod := by
  obtain ⟨k, t, a, b, rfl⟩ := mk_cases x
  fin_cases t
  · simp only [Fin.zero_eta, Fin.isValue] at h
    rw [gdag_mk0] at h
    split_ifs at h <;> simp at h
  · simp only [Fin.mk_one, Fin.isValue] at h
    rw [gdag_mk1] at h
    split_ifs at h <;> simp at h
  · simp only [Fin.reduceFinMk, Fin.isValue] at h ⊢
    rw [gdag_mk2] at h
    rw [ff_mk2]
    by_cases hk : k.val < d
    · rw [if_pos hk] at h
      simp only [Gate.mul.injEq] at h
      subst h
      simp [ff_mk1, ff_mk0, hk]
    · rw [if_neg hk] at h; simp at h

lemma gdag_len (z : Fin n) (x : Nd n d) : (gdag F z x).children.length ≤ n + 2 := by
  obtain ⟨k, t, a, b, rfl⟩ := mk_cases x
  fin_cases t
  · simp only [Fin.zero_eta, Fin.isValue]
    rw [gdag_mk0]; split_ifs <;> simp [Gate.children]
  · simp only [Fin.mk_one, Fin.isValue]
    rw [gdag_mk1]; split_ifs <;> simp [Gate.children]
  · simp only [Fin.reduceFinMk, Fin.isValue]
    rw [gdag_mk2]; split_ifs <;> simp [Gate.children]

theorem clause2_aux (hn : 0 < n) (hd : 1 ≤ d) :
    ∃ Φ : Circuit (IMMVar n d) F, Φ.value = imm F n d ∧ Φ.size ≤ (d + 1) * 3 * n * n * (n + 2) := by
  let z : Fin n := ⟨0, hn⟩
  let r : Nd n d := mk n d ⟨d, by omega⟩ 1 z z
  refine ⟨Build.ofDag (gdag F z) (gdag_acyclic F z) r, ?_, ?_⟩
  · have := Build.ofDag_value (gdag F z) (gdag_acyclic F z) r (ff F n d z)
      (fun a y h => ff_var F n d z a y h) (fun a y h => ff_const F n d z a y h)
      (fun a cs h => ff_add F n d z a cs h) (fun a cs h => ff_mul F n d z a cs h) r
    unfold Circuit.value
    show (Build.ofDag (gdag F z) (gdag_acyclic F z) r).nodeValue
      ((monoEquivOfFin (Nd n d) rfl).symm r) = _
    rw [this, ff_mk1, pm_d, imm_eq F n d hn]
    rfl
  · rw [Build.ofDag_size]
    calc ∑ x, (gdag F z x).children.length ≤ ∑ _x : Nd n d, (n + 2) :=
          Finset.sum_le_sum fun x _ => gdag_len F n d z x
      _ = (d + 1) * 3 * n * n * (n + 2) := by
          simp [Fintype.card_lex]
          ring

end Vals

end Circ

lemma size_arith (n d : ℕ) (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (d + 1) * 3 * n * n * (n + 2) ≤ 18 * (n * d) ^ 18 := by
  have h1 : (d + 1) * 3 * n * n * (n + 2) ≤ (2 * d) * 3 * n * n * (3 * n) := by
    gcongr <;> omega
  have h2 : (2 * d) * 3 * n * n * (3 * n) = 18 * (d * n ^ 3) := by ring
  have h3 : d * n ^ 3 ≤ (n * d) ^ 18 := by
    have hnd : 1 ≤ n * d := Nat.mul_pos hn hd
    calc d * n ^ 3 ≤ d ^ 3 * n ^ 3 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) d)
      _ = (n * d) ^ 3 := by ring
      _ ≤ (n * d) ^ 18 := Nat.pow_le_pow_right hnd (by norm_num)
  omega

theorem clause2 : ∃ K : ℕ, ∀ (F : Type u) [Field F] (n d : ℕ), 1 ≤ n → 1 ≤ d →
      ∃ Φ : Circuit (IMMVar n d) F, Φ.value = imm F n d ∧ Φ.size ≤ K * (n * d) ^ K := by
  refine ⟨18, fun F _ n d hn hd => ?_⟩
  obtain ⟨Φ, h1, h2⟩ := Circ.clause2_aux F n d hn hd
  exact ⟨Φ, h1, h2.trans (size_arith n d hn hd)⟩

namespace Lower

variable {σ F : Type*} [CommRing F]

/-- Nodes that are a child of some node. -/
noncomputable def chSet (Φ : Circuit σ F) : Finset (Fin Φ.numNodes) := by
  classical
  exact Finset.univ.filter fun u => ∃ v, u ∈ (Φ.gate v).children

lemma mem_chSet (Φ : Circuit σ F) (u : Fin Φ.numNodes) :
    u ∈ chSet Φ ↔ ∃ v, u ∈ (Φ.gate v).children := by
  classical
  unfold chSet; simp

lemma card_chSet_le (Φ : Circuit σ F) : (chSet Φ).card ≤ Φ.size := by
  classical
  have : chSet Φ ⊆ Finset.univ.biUnion fun v => (Φ.gate v).children.toFinset := by
    intro u hu
    obtain ⟨v, hv⟩ := (mem_chSet Φ u).1 hu
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, List.mem_toFinset]
    exact ⟨v, hv⟩
  refine (Finset.card_le_card this).trans ?_
  refine Finset.card_biUnion_le.trans ?_
  unfold Circuit.size
  exact Finset.sum_le_sum fun v _ => List.toFinset_card_le _

lemma eval_congr (Φ : Circuit σ F) (ev ev' : σ → F) :
    ∀ v : Fin Φ.numNodes,
    (∀ x, (∃ u, Φ.gate u = .var x ∧ (u = v ∨ u ∈ chSet Φ)) → ev x = ev' x) →
    MvPolynomial.eval ev (Φ.nodeValue v) = MvPolynomial.eval ev' (Φ.nodeValue v) := by
  intro v
  induction v using WellFoundedLT.induction with
  | _ v ih =>
    intro hyp
    have key : ∀ cs : List (Fin Φ.numNodes), (∀ c ∈ cs, c < v ∧ c ∈ chSet Φ) →
        cs.map (fun c => MvPolynomial.eval ev (Φ.nodeValue c)) =
          cs.map (fun c => MvPolynomial.eval ev' (Φ.nodeValue c)) := by
      intro cs hcs
      apply List.map_congr_left
      intro c hc
      apply ih c (hcs c hc).1
      intro x ⟨u, hu, hu'⟩
      apply hyp
      refine ⟨u, hu, ?_⟩
      rcases hu' with h | hu'
      · rw [h]; exact Or.inr (hcs c hc).2
      · exact Or.inr hu'
    have hch : ∀ cs : List (Fin Φ.numNodes), Φ.gate v = .add cs ∨ Φ.gate v = .mul cs →
        ∀ c ∈ cs, c < v ∧ c ∈ chSet Φ := by
      intro cs hcs c hc
      refine ⟨Φ.acyclic v c ?_, (mem_chSet Φ c).2 ⟨v, ?_⟩⟩ <;>
      rcases hcs with h | h <;> simp [h, Gate.children, hc]
    rcases hg : Φ.gate v with x | y | cs | cs
    · rw [Build.nodeValue_var Φ v x hg]
      simp only [MvPolynomial.eval_X]
      exact hyp x ⟨v, hg, Or.inl rfl⟩
    · rw [Build.nodeValue_const Φ v y hg]; simp
    · rw [Build.nodeValue_add Φ v cs hg, map_list_sum, map_list_sum, List.map_map, List.map_map]
      have := key cs (hch cs (Or.inl hg))
      simpa [Function.comp_def] using congrArg List.sum this
    · rw [Build.nodeValue_mul Φ v cs hg, map_list_prod, map_list_prod, List.map_map, List.map_map]
      have := key cs (hch cs (Or.inr hg))
      simpa [Function.comp_def] using congrArg List.prod this

lemma dep_mem [Nontrivial F] (Φ : Circuit σ F) (P : MvPolynomial σ F) (hΦ : Φ.value = P)
    (x : σ) (ev ev' : σ → F) (hag : ∀ y, y ≠ x → ev y = ev' y)
    (hne : MvPolynomial.eval ev P ≠ MvPolynomial.eval ev' P) :
    ∃ u, Φ.gate u = .var x ∧ (u = Φ.root ∨ u ∈ chSet Φ) := by
  by_contra hcon
  apply hne
  rw [← hΦ]
  refine eval_congr Φ ev ev' Φ.root fun y hy => ?_
  by_cases hyx : y = x
  · subst hyx; exact absurd hy hcon
  · exact hag y hyx

theorem size_ge [Nontrivial F] (n k : ℕ) (hn : 0 < n) (Φ : Circuit (IMMVar n (k + 2)) F)
    (hΦ : Φ.value = imm F n (k + 2)) : n ≤ Φ.size := by
  classical
  have hroot : ∀ y, Φ.gate Φ.root ≠ .var y := by
    intro y hy
    have hval : Φ.value = MvPolynomial.X y := by
      unfold Circuit.value; exact Build.nodeValue_var Φ _ y hy
    rw [hΦ] at hval
    obtain ⟨ev, ev', h1, h2⟩ := imm_dep0 F n hn k ⟨0, hn⟩
    obtain ⟨ew, ew', g1, g2⟩ := imm_dep1 F n hn k
    rw [hval] at h2 g2
    simp only [MvPolynomial.eval_X] at h2 g2
    have e1 : y = ((⟨0, by omega⟩ : Fin (k+2)), ⟨0, hn⟩, ⟨0, hn⟩) := by
      by_contra hne; exact h2 (h1 y hne)
    have e2 : y = ((⟨1, by omega⟩ : Fin (k+2)), ⟨0, hn⟩, ⟨0, hn⟩) := by
      by_contra hne; exact g2 (g1 y hne)
    rw [e1] at e2
    simp [Prod.ext_iff] at e2
  have hex : ∀ b : Fin n, ∃ u, Φ.gate u = .var ((⟨0, by omega⟩ : Fin (k+2)), ⟨0, hn⟩, b) ∧
      u ∈ chSet Φ := by
    intro b
    obtain ⟨ev, ev', h1, h2⟩ := imm_dep0 F n hn k b
    obtain ⟨u, hu, hu'⟩ := dep_mem Φ _ hΦ _ ev ev' h1 h2
    refine ⟨u, hu, ?_⟩
    rcases hu' with rfl | hu'
    · exact absurd hu (hroot _)
    · exact hu'
  choose f hf1 hf2 using hex
  have hinj : Function.Injective f := by
    intro b b' h
    have := hf1 b
    rw [h, hf1 b'] at this
    simp only [Gate.var.injEq, Prod.mk.injEq, true_and] at this
    exact this.symm
  calc n = (Finset.univ : Finset (Fin n)).card := by simp
    _ ≤ (chSet Φ).card := Finset.card_le_card_of_injOn f (fun b _ => hf2 b) hinj.injOn
    _ ≤ Φ.size := card_chSet_le Φ

end Lower

namespace Ana

lemma ana (C : ℝ) (hC : 0 < C) (n d : ℕ) (hn : Real.exp (Real.exp (max (2 * C) 1)) ≤ n)
    (hd2 : 2 ≤ d) (hdC : (d : ℝ) ≤ C * Real.log n / Real.log (Real.log n)) :
    0 < Real.log n ∧ 2 * (d : ℝ) ≤ Real.logb 2 n ∧ (d : ℝ) ≤ √(n : ℝ) ∧
      (d : ℝ) * Real.log d ≤ C * Real.log n := by
  have hm1 : (1 : ℝ) ≤ max (2 * C) 1 := le_max_right _ _
  have hm2 : 2 * C ≤ max (2 * C) 1 := le_max_left _ _
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn
  have hLge : Real.exp (max (2 * C) 1) ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hnpos]; exact hn
  have hL1 : (1 : ℝ) < Real.log n := lt_of_lt_of_le (by
    have := Real.add_one_le_exp (max (2 * C) 1); linarith) hLge
  have hL0 : 0 < Real.log n := by linarith
  have hll : max (2 * C) 1 ≤ Real.log (Real.log n) := by
    rw [Real.le_log_iff_exp_le hL0]; exact hLge
  have hll0 : 0 < Real.log (Real.log n) := by linarith
  have hd2' : (2 : ℝ) ≤ d := by exact_mod_cast hd2
  have hdll : (d : ℝ) * Real.log (Real.log n) ≤ C * Real.log n := by
    rwa [le_div_iff₀ hll0] at hdC
  have hdL : 2 * (d : ℝ) ≤ Real.log n := by
    by_contra h
    replace h := not_le.1 h
    -- d * ll ≥ d * 2C, and d * ll ≤ C L < C * 2 d
    nlinarith
  refine ⟨hL0, ?_, ?_, ?_⟩
  · have : Real.log n ≤ Real.logb 2 n := by
      rw [Real.logb, le_div_iff₀ (Real.log_pos (by norm_num))]
      have := Real.log_two_lt_d9
      nlinarith
    linarith
  · have h1 : Real.log n ≤ 2 * √(n : ℝ) := by
      have h2 : Real.log √(n : ℝ) ≤ √(n : ℝ) - 1 := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hnpos)
      rw [Real.log_sqrt hnpos.le] at h2
      linarith
    linarith
  · have hdpos : (0 : ℝ) < d := by linarith
    have : Real.log d ≤ Real.log (Real.log n) :=
      Real.log_le_log hdpos (by linarith)
    calc (d : ℝ) * Real.log d ≤ d * Real.log (Real.log n) := by gcongr
      _ ≤ _ := hdll

lemma exp_third : Real.exp (1 / 3) ≤ 3 / 2 := by
  by_contra h
  replace h := not_le.1 h
  have h3 : (3 / 2 : ℝ) ^ 3 < Real.exp (1 / 3) ^ 3 := pow_lt_pow_left₀ h (by norm_num) (by norm_num)
  have : Real.exp (1 / 3) ^ 3 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [this] at h3
  have := Real.exp_one_lt_d9
  norm_num at h3 this
  linarith

lemma root_pow (R d : ℕ) (hR : 1 ≤ R) (hd : 0 < d) :
    ((d : ℝ) ^ (1 / (R : ℝ))) ^ R = d := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  have : (1 / (R : ℝ)) * (R : ℝ) = 1 := by
    have : (R : ℝ) ≠ 0 := by positivity
    field_simp
  rw [this, Real.rpow_one]

lemma exists_M (R d : ℕ) (hR : 1 ≤ R) (hd : 0 < d) (ht : 3 * (R : ℝ) ≤ (d : ℝ) ^ (1 / (R : ℝ))) :
    (d : ℝ) ≤ ((⌈(d : ℝ) ^ (1 / (R : ℝ))⌉₊ : ℕ) : ℝ) ^ R ∧
      (2 : ℝ) / 3 * ((⌈(d : ℝ) ^ (1 / (R : ℝ))⌉₊ : ℕ) : ℝ) ^ R ≤ d := by
  set t : ℝ := (d : ℝ) ^ (1 / (R : ℝ)) with htdef
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  have ht0 : 0 < t := by linarith
  have htR : t ^ R = d := root_pow R d hR hd
  have hM1 : t ≤ (⌈t⌉₊ : ℝ) := Nat.le_ceil t
  have hM2 : (⌈t⌉₊ : ℝ) < t + 1 := Nat.ceil_lt_add_one ht0.le
  refine ⟨?_, ?_⟩
  · rw [← htR]; exact pow_le_pow_left₀ ht0.le hM1 R
  · have h1 : (⌈t⌉₊ : ℝ) ^ R ≤ (t + 1) ^ R :=
      pow_le_pow_left₀ (by positivity) hM2.le R
    have h2 : (t + 1) ^ R = t ^ R * (1 + 1 / t) ^ R := by
      rw [← mul_pow]; congr 1; field_simp
    have h3 : (1 + 1 / t) ^ R ≤ Real.exp (1 / 3) := by
      have : 1 + 1 / t ≤ Real.exp (1 / t) := by
        have := Real.add_one_le_exp (1 / t); linarith
      calc (1 + 1 / t) ^ R ≤ (Real.exp (1 / t)) ^ R :=
            pow_le_pow_left₀ (by positivity) this R
        _ = Real.exp (R * (1 / t)) := by rw [← Real.exp_nat_mul]
        _ ≤ Real.exp (1 / 3) := by
          apply Real.exp_le_exp.2
          rw [mul_one_div, div_le_div_iff₀ ht0 (by norm_num)]
          linarith
    have h4 := exp_third
    have htpos : 0 < t ^ R := by positivity
    calc (2 : ℝ) / 3 * (⌈t⌉₊ : ℝ) ^ R ≤ 2 / 3 * (t ^ R * (1 + 1 / t) ^ R) := by
          rw [← h2]; gcongr
      _ ≤ 2 / 3 * (t ^ R * (3 / 2)) := by gcongr; linarith
      _ = t ^ R := by ring
      _ = d := htR

lemma R_pos (Δ : ℕ) (hΔ : 1 ≤ Δ) : 1 ≤ R Δ := by
  unfold R fibF
  have : Nat.fib 3 ≤ Nat.fib (Δ + 1 + 1) := Nat.fib_mono (by omega)
  have h3 : Nat.fib 3 = 2 := by decide
  omega

theorem clause3 (Δ : ℕ) (hΔ : 1 ≤ Δ) (C : ℝ) (hC : 0 < C) : ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∀ (F : Type u) [Field F] (p : ℕ), p.Prime → ∀ [CharP F p] (n d : ℕ), n₀ ≤ n → 2 ≤ d →
        (d : ℝ) ≤ C * Real.log n / Real.log (Real.log n) →
        ∀ Φ : Circuit (IMMVar n d) F, Φ.value = imm F n d → Φ.HasProductDepthLE Δ →
          Real.exp (c * (d : ℝ) ^ (1 / (R Δ : ℝ)) / (p : ℝ) ^ 2 * Real.log n) ≤ (Φ.size : ℝ) := by
  obtain ⟨K, c₁, hK, hc₁, n₁, hsib⟩ := proof_theorem_1_2_bound.{u} Δ hΔ
  have hR1 := R_pos Δ hΔ
  have hR1' : (1 : ℝ) ≤ (R Δ : ℝ) := by exact_mod_cast hR1
  set X0 : ℝ := max (max 200 (2 * K * C / c₁)) (3 * (R Δ : ℝ)) with hX0
  have hX0a : 200 ≤ X0 := (le_max_left _ _).trans (le_max_left _ _)
  have hX0b : 2 * K * C / c₁ ≤ X0 := (le_max_right _ _).trans (le_max_left _ _)
  have hX0c : 3 * (R Δ : ℝ) ≤ X0 := le_max_right _ _
  have hX0pos : 0 < X0 := by linarith
  refine ⟨min (c₁ / 2) (1 / X0), lt_min (by positivity) (by positivity),
    max n₁ ⌈Real.exp (Real.exp (max (2 * C) 1))⌉₊, ?_⟩
  intro F _ p hp _ n d hn hd hdC Φ hΦ hdep
  have hn1 : n₁ ≤ n := (le_max_left _ _).trans hn
  have hn2 : Real.exp (Real.exp (max (2 * C) 1)) ≤ n :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_right _ _).trans hn)
  obtain ⟨hL0, h2d, hdsq, hdlog⟩ := Ana.ana C hC n d hn2 hd hdC
  have hnpos : (0 : ℝ) < n := lt_of_lt_of_le (Real.exp_pos _) hn2
  have hp2 : (4 : ℝ) ≤ (p : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    nlinarith
  have hp2pos : (0 : ℝ) < (p : ℝ) ^ 2 := by linarith
  set t : ℝ := (d : ℝ) ^ (1 / (R Δ : ℝ)) with htdef
  have hd' : (2 : ℝ) ≤ d := by exact_mod_cast hd
  have ht0 : 0 ≤ t := by positivity
  set x : ℝ := t / (p : ℝ) ^ 2 with hxdef
  have hx0 : 0 ≤ x := by positivity
  set c : ℝ := min (c₁ / 2) (1 / X0) with hcdef
  have hc1 : c ≤ c₁ / 2 := min_le_left _ _
  have hc2 : c ≤ 1 / X0 := min_le_right _ _
  have hc0 : 0 < c := lt_min (by positivity) (by positivity)
  have hexp : c * t / (p : ℝ) ^ 2 * Real.log n = c * x * Real.log n := by
    rw [hxdef]; ring
  rw [hexp]
  by_cases hx : x < X0
  · -- small case: the size is at least `n`
    obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
    have hcx : c * x ≤ 1 := by
      calc c * x ≤ 1 / X0 * x := by gcongr
        _ ≤ 1 / X0 * X0 := by gcongr
        _ = 1 := by field_simp
    have h1 : c * x * Real.log n ≤ Real.log n := by nlinarith
    calc Real.exp (c * x * Real.log n) ≤ Real.exp (Real.log n) := Real.exp_le_exp.2 h1
      _ = n := Real.exp_log hnpos
      _ ≤ (Φ.size : ℝ) := by
        exact_mod_cast Lower.size_ge n k (by
          by_contra h0
          have : n = 0 := by omega
          subst this; simp at hnpos) Φ hΦ
  · replace hx := not_lt.1 hx
    have hdpos : 0 < d := by omega
    have htx : t = x * (p : ℝ) ^ 2 := by rw [hxdef, div_mul_cancel₀ _ hp2pos.ne']
    have ht3 : 3 * (R Δ : ℝ) ≤ t := by
      rw [htx]; nlinarith
    obtain ⟨hM1, hM2⟩ := Ana.exists_M (R Δ) d hR1 hdpos ht3
    have hMp : 200 * p ^ 2 ≤ ⌈t⌉₊ := by
      have : ((200 * p ^ 2 : ℕ) : ℝ) ≤ (⌈t⌉₊ : ℝ) := by
        push_cast
        calc (200 : ℝ) * (p : ℝ) ^ 2 ≤ X0 * (p : ℝ) ^ 2 := by gcongr
          _ ≤ x * (p : ℝ) ^ 2 := by gcongr
          _ = t := htx.symm
          _ ≤ _ := Nat.le_ceil t
      exact_mod_cast this
    have hMd : d ≤ ⌈t⌉₊ ^ R Δ := by exact_mod_cast hM1
    have hbound := hsib F p hp n d ⌈t⌉₊ hn1 hd hMp hM2 hMd h2d hdsq Φ hΦ hdep
    have hdpos' : (0 : ℝ) < d := by linarith
    have hrw : (d : ℝ) ^ (-(K * (d : ℝ))) * (n : ℝ) ^ (c₁ * t / (p : ℝ) ^ 2) =
        Real.exp (Real.log d * (-(K * (d : ℝ))) + Real.log n * (c₁ * x)) := by
      rw [Real.rpow_def_of_pos hdpos', Real.rpow_def_of_pos hnpos, ← Real.exp_add]
      congr 2
      rw [hxdef]; ring
    rw [hrw] at hbound
    refine le_trans (Real.exp_le_exp.2 ?_) hbound
    have e1 : K * C ≤ c₁ / 2 * x := by
      have : 2 * K * C ≤ c₁ * x := by
        have := hX0b.trans hx
        rw [div_le_iff₀ hc₁] at this
        linarith [mul_comm x c₁]
      linarith
    have e2 : K * ((d : ℝ) * Real.log d) ≤ K * (C * Real.log n) :=
      mul_le_mul_of_nonneg_left hdlog hK.le
    have e3 : K * C * Real.log n ≤ c₁ / 2 * x * Real.log n :=
      mul_le_mul_of_nonneg_right e1 hL0.le
    have e4 : c * x * Real.log n ≤ c₁ / 2 * x * Real.log n := by
      have := mul_le_mul_of_nonneg_right hc1 hx0
      exact mul_le_mul_of_nonneg_right this hL0.le
    nlinarith

end Ana

end Dev

theorem chk_theorem_1_2 :
    (∀ (F : Type u) [Field F] (n d : ℕ), 1 ≤ n → 1 ≤ d →
      IsSetMultilinearOn Prod.fst Finset.univ (imm F n d) ∧
      (imm F n d).IsHomogeneous d ∧ imm F n d ≠ 0) ∧
    (∃ K : ℕ, ∀ (F : Type u) [Field F] (n d : ℕ), 1 ≤ n → 1 ≤ d →
      ∃ Φ : Circuit (IMMVar n d) F, Φ.value = imm F n d ∧ Φ.size ≤ K * (n * d) ^ K) ∧
    (∀ Δ : ℕ, 1 ≤ Δ → ∀ C : ℝ, 0 < C → ∃ c : ℝ, 0 < c ∧ ∃ n₀ : ℕ,
      ∀ (F : Type u) [Field F] (p : ℕ), p.Prime → ∀ [CharP F p] (n d : ℕ), n₀ ≤ n → 2 ≤ d →
        (d : ℝ) ≤ C * Real.log n / Real.log (Real.log n) →
        ∀ Φ : Circuit (IMMVar n d) F, Φ.value = imm F n d → Φ.HasProductDepthLE Δ →
          Real.exp (c * (d : ℝ) ^ (1 / (R Δ : ℝ)) / (p : ℝ) ^ 2 * Real.log n) ≤ (Φ.size : ℝ)) :=
  ⟨fun F _ n d hn hd => Dev.clause1 F n d hn hd, Dev.clause2,
    fun Δ hΔ C hC => Dev.Ana.clause3 Δ hΔ C hC⟩

end SetMultCost
end

theorem solution : type_of% @SetMultCost.chk_theorem_1_2 := @SetMultCost.chk_theorem_1_2
