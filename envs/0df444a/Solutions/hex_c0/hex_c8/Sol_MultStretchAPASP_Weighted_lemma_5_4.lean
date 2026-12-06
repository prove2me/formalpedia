-- Prove2me | solution 1 for MultStretchAPASP.Weighted.lemma_5_4
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-06T06:25:32.623901+00:00
-- url     : https://prove2.me/submissions/54feb975-f04e-44af-8c87-2acec17f2d89

import Mathlib
import Definitions.hex_3f.hex_0f.Def_MultStretchAPASP_Weighted_Graph
import Definitions.hex_e3.hex_63.Def_MultStretchAPASP_Weighted_MinPlus
import Definitions.hex_31.hex_27.Def_MultStretchAPASP_Weighted_Alg10

set_option autoImplicit false

open scoped ENNReal NNReal

namespace MS54
open MultStretchAPASP.Weighted

variable {n : ℕ}

lemma dist_le_walk (w : WMat n) (l : List (Fin n)) (x y : Fin n)
    (hl : l.head? = some x ∧ l.getLast? = some y) : dist w x y ≤ walkWt w l :=
  iInf₂_le l hl

lemma dist_self_zero (w : WMat n) (x : Fin n) : dist w x x = 0 :=
  le_antisymm (le_trans (dist_le_walk w [x] x x ⟨rfl, rfl⟩) (le_of_eq rfl)) zero_le

lemma dist_le_edge (w : WMat n) (x y : Fin n) : dist w x y ≤ w x y := by
  have := dist_le_walk w [x, y] x y ⟨rfl, rfl⟩
  simpa [walkWt] using this

/-- One edge followed by a shortest walk. -/
lemma dist_le_edge_add (w : WMat n) (x b y : Fin n) : dist w x y ≤ w x b + dist w b y := by
  unfold MultStretchAPASP.Weighted.dist
  rw [ENNReal.add_iInf]
  refine le_iInf fun l => ?_
  rw [ENNReal.add_iInf]
  refine le_iInf fun hl => ?_
  obtain ⟨h1, h2⟩ := hl
  cases l with
  | nil => simp at h1
  | cons a t =>
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    have hw : walkWt w (x :: a :: t) = w x a + walkWt w (a :: t) := rfl
    rw [← hw]
    refine iInf₂_le (x :: a :: t) ⟨rfl, ?_⟩
    rw [List.getLast?_cons_cons]
    exact h2

lemma walk_tri (w : WMat n) (y : Fin n) :
    ∀ (l : List (Fin n)) (x z : Fin n), l.head? = some x → l.getLast? = some z →
      dist w x y ≤ walkWt w l + dist w z y := by
  intro l
  induction l with
  | nil => intro x z h1; simp at h1
  | cons a t ih =>
    intro x z h1 h2
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h2
      subst h2
      simp [walkWt]
    | cons b t' =>
      have hw : walkWt w (a :: b :: t') = w a b + walkWt w (b :: t') := rfl
      rw [List.getLast?_cons_cons] at h2
      have := ih b z rfl h2
      calc dist w a y ≤ w a b + dist w b y := dist_le_edge_add w a b y
        _ ≤ w a b + (walkWt w (b :: t') + dist w z y) := by gcongr
        _ = walkWt w (a :: b :: t') + dist w z y := by rw [hw, add_assoc]

lemma dist_tri (w : WMat n) (x z y : Fin n) : dist w x y ≤ dist w x z + dist w z y := by
  conv_rhs => rw [MultStretchAPASP.Weighted.dist]
  rw [ENNReal.iInf_add]
  refine le_iInf fun l => ?_
  rw [ENNReal.iInf_add]
  refine le_iInf fun hl => walk_tri w y l x z hl.1 hl.2

lemma dist_mono_walk (w W : WMat n) (hW : ∀ a b, dist w a b ≤ W a b) :
    ∀ (l : List (Fin n)) (x y : Fin n), l.head? = some x → l.getLast? = some y →
      dist w x y ≤ walkWt W l := by
  intro l
  induction l with
  | nil => intro x y h1; simp at h1
  | cons a t ih =>
    intro x y h1 h2
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h2
      subst h2
      rw [dist_self_zero]
      exact zero_le
    | cons b t' =>
      have hw : walkWt W (a :: b :: t') = W a b + walkWt W (b :: t') := rfl
      rw [List.getLast?_cons_cons] at h2
      rw [hw]
      calc dist w a y ≤ dist w a b + dist w b y := dist_tri w a b y
        _ ≤ W a b + walkWt W (b :: t') := add_le_add (hW a b) (ih b y rfl h2)

lemma dist_mono (w W : WMat n) (hW : ∀ a b, dist w a b ≤ W a b) (x y : Fin n) :
    dist w x y ≤ dist W x y :=
  le_iInf₂ fun l hl => dist_mono_walk w W hW l x y hl.1 hl.2

lemma dist_symm_le (w : WMat n) (hs : ∀ a b, w a b = w b a) (x y : Fin n) :
    dist w y x ≤ dist w x y := by
  refine le_iInf₂ fun l hl => ?_
  revert x
  induction l with
  | nil => intro x hl; simp at hl
  | cons a t ih =>
    intro x hl
    obtain ⟨h1, h2⟩ := hl
    simp only [List.head?_cons, Option.some.injEq] at h1
    subst h1
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at h2
      subst h2
      rw [dist_self_zero]
      exact zero_le
    | cons b t' =>
      have hw : walkWt w (a :: b :: t') = w a b + walkWt w (b :: t') := rfl
      rw [List.getLast?_cons_cons] at h2
      rw [hw]
      calc dist w y a ≤ dist w y b + dist w b a := dist_tri w y b a
        _ ≤ walkWt w (b :: t') + w a b :=
            add_le_add (ih b ⟨rfl, h2⟩) (by rw [hs a b]; exact dist_le_edge w b a)
        _ = w a b + walkWt w (b :: t') := add_comm _ _

lemma dist_symm (w : WMat n) (hs : ∀ a b, w a b = w b a) (x y : Fin n) :
    dist w x y = dist w y x :=
  le_antisymm (dist_symm_le w hs y x) (dist_symm_le w hs x y)

/-- Integer weights give integer (or infinite) walk weights. -/
lemma walkWt_int (w : WMat n) (hi : ∀ x y : Fin n, w x y ≠ ⊤ → ∃ k : ℕ, w x y = (k : ℝ≥0∞)) :
    ∀ l : List (Fin n), walkWt w l = ⊤ ∨ ∃ k : ℕ, walkWt w l = (k : ℝ≥0∞) := by
  intro l
  induction l with
  | nil => exact Or.inr ⟨0, by simp [walkWt]⟩
  | cons a t ih =>
    cases t with
    | nil => exact Or.inr ⟨0, by simp [walkWt]⟩
    | cons b t' =>
      have hw : walkWt w (a :: b :: t') = w a b + walkWt w (b :: t') := rfl
      rw [hw]
      by_cases hab : w a b = ⊤
      · left; rw [hab, top_add]
      · obtain ⟨k, hk⟩ := hi a b hab
        rcases ih with h | ⟨m, hm⟩
        · left; rw [h, add_top]
        · right; exact ⟨k + m, by rw [hk, hm]; push_cast; rfl⟩

lemma dist_int (w : WMat n) (hi : ∀ x y : Fin n, w x y ≠ ⊤ → ∃ k : ℕ, w x y = (k : ℝ≥0∞))
    (x y : Fin n) : dist w x y = ⊤ ∨ ∃ k : ℕ, dist w x y = (k : ℝ≥0∞) := by
  classical
  by_cases hex : ∃ k : ℕ, ∃ l : List (Fin n), (l.head? = some x ∧ l.getLast? = some y) ∧
      walkWt w l = (k : ℝ≥0∞)
  · right
    refine ⟨Nat.find hex, le_antisymm ?_ ?_⟩
    · obtain ⟨l, hl, hk⟩ := Nat.find_spec hex
      rw [← hk]
      exact iInf₂_le l hl
    · refine le_iInf₂ fun l hl => ?_
      rcases walkWt_int w hi l with h | ⟨m, hm⟩
      · rw [h]; exact le_top
      · rw [hm]
        exact_mod_cast Nat.find_min' hex ⟨l, hl, hm⟩
  · left
    refine eq_top_iff.2 (le_iInf₂ fun l hl => ?_)
    rcases walkWt_int w hi l with h | ⟨m, hm⟩
    · rw [h]
    · exact absurd ⟨m, l, hl, hm⟩ hex

section Inv

variable (w : WMat n)

/-- The invariant: no entry underestimates the distance. -/
def Inv (d : Table n) : Prop := ∀ x y, dist w x y ≤ d x y

lemma inv_setEntry (d : Table n) (hd : Inv w d) (a b : Fin n) (val : ℝ≥0∞)
    (hv : dist w a b ≤ val) : Inv w (setEntry d a b val) := by
  intro x y
  unfold setEntry
  split_ifs with h
  · obtain ⟨rfl, rfl⟩ := h; exact hv
  · exact hd x y

variable (hs : ∀ a b, w a b = w b a)
include hs

lemma inv_alg5 (H : WMat n) (hH : ∀ a b, dist w a b ≤ H a b) (S : Finset (Fin n))
    (d : Table n) (hd : Inv w d) : Inv w (alg5 H S d) := by
  have hstar : ∀ u, ∀ a b, dist w a b ≤ starAug H d u a b := by
    intro u a b
    unfold starAug
    refine le_min (hH a b) ?_
    split_ifs with h1 h2
    · subst h1; exact hd a b
    · subst h2; rw [dist_symm w hs]; exact hd b a
    · exact le_top
  intro x y
  unfold alg5
  refine le_min (hd x y) (le_min ?_ ?_)
  · split_ifs
    · exact dist_mono w _ (hstar x) x y
    · exact le_top
  · split_ifs
    · rw [dist_symm w hs]; exact dist_mono w _ (hstar y) y x
    · exact le_top

lemma inv_pivotStep (p : Fin n → Fin n) (uv : Fin n × Fin n) (d : Table n) (hd : Inv w d) :
    Inv w (pivotStep w p uv d) := by
  unfold pivotStep
  simp only
  have key : ∀ e : Table n, Inv w e →
      dist w (p uv.1) uv.2 ≤ min (dist w (p uv.1) uv.1 + e uv.1 uv.2) (e (p uv.1) uv.2) := by
    intro e he
    refine le_min ?_ (he _ _)
    exact le_trans (dist_tri w _ uv.1 _) (add_le_add le_rfl (he _ _))
  have h1 := inv_setEntry w d hd (p uv.1) uv.2 _ (key d hd)
  refine inv_setEntry w _ h1 uv.2 (p uv.1) _ ?_
  rw [dist_symm w hs]
  exact key _ h1

lemma inv_foldl_pivot (p : Fin n → Fin n) :
    ∀ (ord : List (Fin n × Fin n)) (d : Table n), Inv w d →
      Inv w (ord.foldl (fun e uv => pivotStep w p uv e) d) := by
  intro ord
  induction ord with
  | nil => intro d hd; exact hd
  | cons a t ih =>
    intro d hd
    exact ih _ (inv_pivotStep w hs p a d hd)

omit hs in
lemma inv_restrict (S : Finset (Fin n)) : ∀ a b, dist w a b ≤ restrictBelow w S a b := by
  intro a b
  unfold restrictBelow
  split_ifs
  · exact dist_le_edge w a b
  · exact le_top

lemma inv_line11 (S : Finset (Fin n)) (ε : ℝ) (d d' : Table n) (hd : Inv w d)
    (h : Line11Out S ε d d') : Inv w d' := by
  obtain ⟨dbar, happ, rfl⟩ := h
  have hmp : ∀ x y, dist w x y ≤ minPlus S d d x y := by
    intro x y
    unfold minPlus
    refine le_iInf₂ fun k _ => ?_
    exact le_trans (dist_tri w x k y) (add_le_add (hd x k) (hd k y))
  intro x y
  refine le_min (hd x y) (le_min ?_ ?_)
  · exact le_trans (hmp x y) (happ x (Finset.mem_univ _) y (Finset.mem_univ _)).1
  · rw [dist_symm w hs]
    exact le_trans (hmp y x) (happ y (Finset.mem_univ _) x (Finset.mem_univ _)).1

lemma inv_alg7 (hi : ∀ x y : Fin n, w x y ≠ ⊤ → ∃ k : ℕ, w x y = (k : ℝ≥0∞))
    (S : Finset (Fin n)) (ε : ℝ) (d d' : Table n) (hd : Inv w d)
    (h : Alg7Out w S ε d d') : Inv w d' := by
  obtain ⟨δbar, hδ, rfl⟩ := h
  have hfl : ∀ a b, a ∈ S → dist w a b ≤ ennFloor (δbar a b) := by
    intro a b ha
    have hle := (hδ a ha b).1
    unfold ennFloor
    split_ifs with htop
    · exact le_top
    · rcases dist_int w hi a b with h | ⟨k, hk⟩
      · rw [h] at hle; exact absurd (top_le_iff.1 hle) htop
      · rw [hk] at hle ⊢
        have : (k : ℝ) ≤ (δbar a b).toReal := by
          have := ENNReal.toReal_mono htop hle
          simpa using this
        exact_mod_cast Nat.le_floor this
  intro x y
  refine le_min (hd x y) (le_min ?_ ?_)
  · split_ifs with hx
    · exact hfl x y hx
    · exact le_top
  · split_ifs with hy
    · rw [dist_symm w hs]; exact hfl y x hy
    · exact le_top

lemma inv_updStep (p : Fin n → Fin n) (M : Table n) (xx : Fin n × Fin n) (d : Table n)
    (hd : Inv w d) (hM : dist w (p xx.1) xx.2 ≤ M (p xx.1) xx.2) : Inv w (updStep p M xx d) := by
  unfold updStep
  simp only
  have h1 := inv_setEntry w d hd xx.1 xx.2 (min (d xx.1 xx.2) (d xx.1 (p xx.1) + M (p xx.1) xx.2))
    (le_min (hd _ _) (le_trans (dist_tri w _ (p xx.1) _) (add_le_add (hd _ _) hM)))
  refine inv_setEntry w _ h1 xx.2 xx.1 _ (le_min ?_ (h1 _ _))
  rw [dist_symm w hs]
  exact h1 _ _

lemma inv_foldl_upd (p : Fin n → Fin n) (M : Table n) (B Y : Finset (Fin n))
    (hMb : ∀ x ∈ B, ∀ x' ∈ Y, dist w (p x) x' ≤ M (p x) x') :
    ∀ (ord : List (Fin n × Fin n)) (e : Table n), Inv w e →
      (∀ xx ∈ ord, xx.1 ∈ B ∧ xx.2 ∈ Y) →
      Inv w (ord.foldl (fun e xx => updStep p M xx e) e) := by
  intro ord
  induction ord with
  | nil => intro e he _; exact he
  | cons a t ih =>
    intro e he hmem
    simp only [List.foldl_cons]
    have ha := hmem a List.mem_cons_self
    exact ih _ (inv_updStep w hs p M a e he (hMb _ ha.1 _ ha.2))
      (fun xx hxx => hmem xx (List.mem_cons_of_mem _ hxx))

lemma inv_bucketStep (ε : ℝ) (p : Fin n → Fin n) (Bfam : ℕ → Finset (Fin n)) (j i : ℕ)
    (d d' : Table n) (hd : Inv w d) (h : BucketStep ε w p Bfam j i d d') : Inv w d' := by
  obtain ⟨M, ord, hM, hord, rfl⟩ := h
  obtain ⟨Mbar, happ, hMeq⟩ := hM
  set B := Bfam i
  set Y := Bfam i ∪ Bfam (i + 1)
  set o₁ : ℝ≥0∞ := (((2 * i * 2 ^ j : ℕ) : ℝ≥0) : ℝ≥0∞)
  set o₂ : ℝ≥0∞ := (((i * 2 ^ j : ℕ) : ℝ≥0) : ℝ≥0∞)
  have hA : ∀ r k, dist w r k ≤ matA w p d B r k := by
    intro r k
    unfold matA
    refine le_iInf₂ fun x _ => ?_
    split_ifs with hc
    · obtain ⟨rfl, _, _⟩ := hc
      exact le_trans (dist_tri w _ x _) (add_le_add (hd _ _) (dist_le_edge w x k))
    · exact le_top
  have hB : ∀ k y, dist w k y ≤ matB p d Y k y := by
    intro k y
    unfold matB
    split_ifs
    · rw [dist_symm w hs]; exact hd y k
    · exact le_top
  have hMb : ∀ x ∈ B, ∀ x' ∈ Y, dist w (p x) x' ≤ M (p x) x' := by
    intro x hx x' hx'
    have hr : p x ∈ B.image p := Finset.mem_image_of_mem p hx
    rw [hMeq (p x) hr x' hx']
    refine le_trans ?_ (add_le_add (happ (p x) hr x' hx').1 le_rfl)
    unfold minPlus
    rw [ENNReal.iInf_add]
    refine le_iInf fun k => ?_
    rw [ENNReal.iInf_add]
    refine le_iInf fun _ => ?_
    calc dist w (p x) x' ≤ dist w (p x) k + dist w k x' := dist_tri w _ k _
      _ ≤ matA w p d B (p x) k + matB p d Y k x' := add_le_add (hA _ _) (hB _ _)
      _ ≤ (matA w p d B (p x) k - o₁ + o₁) + (matB p d Y k x' - o₂ + o₂) :=
          add_le_add le_tsub_add le_tsub_add
      _ = matA w p d B (p x) k - o₁ + (matB p d Y k x' - o₂) + (o₁ + o₂) := by ring
  have hmem : ∀ xx ∈ ord, xx.1 ∈ B ∧ xx.2 ∈ Y := by
    intro xx hxx
    have := (hord.2 xx).1 hxx
    simpa [Finset.mem_product] using this
  exact inv_foldl_upd w hs p M B Y hMb ord d hd hmem


omit hs in
lemma inv_relfold {β : Type*} (R : β → Table n → Table n → Prop)
    (hR : ∀ b d d', Inv w d → R b d d' → Inv w d') :
    ∀ (l : List β) (d d' : Table n), RelFold R l d d' → Inv w d → Inv w d' := by
  intro l d d' h
  induction h with
  | nil d => exact id
  | cons b l d d₁ d₂ h1 _ ih => exact fun hd => ih (hR b d d₁ hd h1)

lemma inv_line12 (ε : ℝ) (p : Fin n → Fin n) (j : ℕ) (d d' : Table n) (hd : Inv w d)
    (h : Line12Iter ε w p j d d') : Inv w d' := by
  obtain ⟨l, _, hf⟩ := h
  exact inv_relfold w (BucketStep ε w p (bucket p d j) j)
    (fun i e e' he hb => inv_bucketStep w hs ε p _ j i e e' he hb) l d d' hf hd

lemma inv_init (S : Finset (Fin n)) (p : Fin n → Fin n) (hp : IsPivotMap w S p) :
    Inv w (initTable w S p) := by
  intro x y
  unfold initTable
  split_ifs with h1 h2
  · subst h1; rw [← (hp x).2]
  · subst h2; rw [← (hp y).2, dist_symm w hs]
  · exact dist_le_edge w x y

theorem main (Wmax : ℕ) (hw : IsIntWGraph Wmax w) (S : Finset (Fin n)) (d : Table n)
    (hd : Alg10Run w Wmax S d) (u v : Fin n) : dist w u v ≤ d u v := by
  have hi : ∀ x y : Fin n, w x y ≠ ⊤ → ∃ k : ℕ, w x y = (k : ℝ≥0∞) := by
    intro x y hxy
    obtain ⟨k, _, _, hk⟩ := hw.2 x y hxy
    exact ⟨k, hk⟩
  have hR := inv_restrict w S
  have hw0 : Inv w w := fun x y => dist_le_edge w x y
  unfold Alg10Run at hd
  split_ifs at hd with hS
  · subst hd
    exact inv_alg5 w hs _ hR Finset.univ _ (inv_alg5 w hs _ hR Finset.univ _ (inv_alg5 w hs _ hR Finset.univ _
      (inv_alg5 w hs _ hR Finset.univ _ hw0))) u v
  · obtain ⟨p, ord, d₁₀, d₁₁, d₂₇, hp, _, h7, h11, h12, rfl⟩ := hd
    have i0 := inv_foldl_pivot w hs p ord _ (inv_init w hs S p hp)
    have i1 := inv_alg5 w hs _ hR Finset.univ _ (inv_alg5 w hs _ hR Finset.univ _ i0)
    have i10 := inv_alg7 w hs hi S _ _ _ i1 h7
    have i11 := inv_line11 w hs S _ _ _ i10 h11
    have i27 := inv_relfold w (Line12Iter (1 / 20) w p) (fun j e e' he hb => inv_line12 w hs _ p j e e' he hb) _ _ _
      h12 i11
    exact inv_alg5 w hs _ hR Finset.univ _ (inv_alg5 w hs _ hR Finset.univ _ i27) u v

end Inv

end MS54

open MultStretchAPASP.Weighted in
theorem solution {n : ℕ} (Wmax : ℕ) (w : WMat n) (hw : IsIntWGraph Wmax w)
    (S : Finset (Fin n)) (d : Table n) (hd : Alg10Run w Wmax S d) (u v : Fin n) :
    dist w u v ≤ d u v :=
  MS54.main w hw.1.1 Wmax hw S d hd u v

#print axioms solution
