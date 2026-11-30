-- Prove2me | solution 1 for DenseProdQSAT.Testing.weighted_density
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:41:46.637668+00:00
-- url     : https://prove2.me/submissions/364ce4be-0988-4e21-b7c8-d3bd175acd09

import Definitions.hex_12.hex_75.Def_DenseProdQSAT_Testing_Extension
set_option autoImplicit false

namespace DenseProdQSAT.Testing

section WD

variable {n k d : ℕ}

/-- Extension space with an arbitrary predicate selecting the active supports. -/
noncomputable def LP (Φ : Instance n k d) (X : Finset (Fin n)) (P : Supports n k → Prop)
    (φ : States n d) : Submodule ℂ (QVector d X) :=
  ⨅ (S : Supports n k) (hXS : X ⊆ S.val) (_ : P S),
    LinearMap.ker ((Matrix.toLin' (Φ.projector S)).comp (MixedTensor X S.val hXS φ))

lemma mem_LP (Φ : Instance n k d) (X : Finset (Fin n)) (P : Supports n k → Prop)
    (φ : States n d) (u : QVector d X) :
    u ∈ LP Φ X P φ ↔ ∀ (S : Supports n k) (h : X ⊆ S.val), P S →
      (Φ.projector S).mulVec (MixedTensor X S.val h φ u) = 0 := by
  simp [LP, Submodule.mem_iInf, Matrix.toLin'_apply]

lemma LP_anti (Φ : Instance n k d) (X : Finset (Fin n)) (P P' : Supports n k → Prop)
    (φ : States n d) (h : ∀ S, X ⊆ S.val → P S → P' S) : LP Φ X P' φ ≤ LP Φ X P φ := by
  intro u hu
  rw [mem_LP] at hu ⊢
  exact fun S hS hP => hu S hS (h S hS hP)

lemma LP_congr (Φ : Instance n k d) (X : Finset (Fin n)) (P P' : Supports n k → Prop)
    (φ : States n d) (h : ∀ S, X ⊆ S.val → (P S ↔ P' S)) : LP Φ X P φ = LP Φ X P' φ :=
  le_antisymm (LP_anti Φ X P' P φ (fun S hS => (h S hS).2))
    (LP_anti Φ X P P' φ (fun S hS => (h S hS).1))

lemma ext_eq_LP (Φ : Instance n k d) (G X : Finset (Fin n)) (φ : States n d) :
    ExtensionSpace Φ G X φ = LP Φ X (fun S => S.val ⊆ G ∪ X ∧ True) φ := by
  rw [show ExtensionSpace Φ G X φ = LP Φ X (fun S => S.val ⊆ G ∪ X) φ from rfl]
  exact LP_congr _ _ _ _ _ (fun S _ => by simp)

/-- Products over a subtype rewritten as Finset products. -/
lemma prod_sub_eq {S T : Finset (Fin n)} (hT : T ⊆ S) (φ : States n d) (a : Config d S) :
    ∏ z : ↥T, φ z (a ⟨z.val, hT z.property⟩) =
      ∏ z ∈ T, (if h : z ∈ S then φ z (a ⟨z, h⟩) else 1) := by
  rw [← Finset.prod_coe_sort T]
  refine Fintype.prod_congr _ _ (fun z => ?_)
  simp [hT z.property]

/-- tensor of a vector on `X` with a single-qudit vector at `x`. -/
def tens {X : Finset (Fin n)} (x : Fin n) (u : QVector d X) (w : Fin d → ℂ) :
    QVector d (insert x X) :=
  fun a => u (fun y => a ⟨y.val, Finset.mem_insert_of_mem y.property⟩) *
    w (a ⟨x, Finset.mem_insert_self x X⟩)

def vecOf (x : Fin n) (w : Fin d → ℂ) : QVector d ({x} : Finset (Fin n)) :=
  fun a => w (a ⟨x, Finset.mem_singleton_self x⟩)

lemma mixed_tens {X S : Finset (Fin n)} {x : Fin n} (hxX : x ∉ X) (hxS : x ∈ S)
    (h1 : X ⊆ S) (h2 : insert x X ⊆ S) (φ : States n d) (u : QVector d X) :
    MixedTensor (insert x X) S h2 φ (tens x u (φ x)) = MixedTensor X S h1 φ u := by
  funext a
  simp only [MixedTensor, LinearMap.coe_mk, AddHom.coe_mk, tens]
  rw [prod_sub_eq (Finset.sdiff_subset) φ a, prod_sub_eq (Finset.sdiff_subset) φ a]
  have hx : x ∈ S \ X := Finset.mem_sdiff.mpr ⟨hxS, hxX⟩
  rw [← Finset.mul_prod_erase (S \ X) _ hx, Finset.sdiff_insert]
  simp only [dif_pos hxS]
  ring

lemma mixed_vecOf {S : Finset (Fin n)} {x : Fin n} (hxS : x ∈ S)
    (h : ({x} : Finset (Fin n)) ⊆ S) (φ : States n d) :
    MixedTensor {x} S h φ (vecOf x (φ x)) = ProductVector S φ := by
  funext a
  simp only [MixedTensor, LinearMap.coe_mk, AddHom.coe_mk, vecOf, ProductVector]
  rw [prod_sub_eq (Finset.sdiff_subset) φ a]
  have e : ∏ z : ↥S, φ z (a z) = ∏ z ∈ S, (if h : z ∈ S then φ z (a ⟨z, h⟩) else 1) := by
    rw [← Finset.prod_coe_sort S]
    refine Fintype.prod_congr _ _ (fun z => ?_)
    simp [z.property]
  rw [e, ← Finset.mul_prod_erase S _ hxS, Finset.sdiff_singleton_eq_erase]
  simp [dif_pos hxS]

/-- The splitting lemma (partition of constraints according to whether they contain `x`). -/
lemma mem_split (Φ : Instance n k d) (G X : Finset (Fin n)) (x : Fin n) (hxX : x ∉ X)
    (Q : Supports n k → Prop) (φ : States n d) (u : QVector d X) :
    u ∈ LP Φ X (fun S => S.val ⊆ insert x G ∪ X ∧ Q S) φ ↔
      u ∈ LP Φ X (fun S => S.val ⊆ G ∪ X ∧ Q S) φ ∧
      tens x u (φ x) ∈ LP Φ (insert x X) (fun S => S.val ⊆ G ∪ insert x X ∧ Q S) φ := by
  simp only [mem_LP]
  constructor
  · intro hu
    refine ⟨fun S hS hP => hu S hS ⟨hP.1.trans ?_, hP.2⟩, fun S hS hP => ?_⟩
    · intro y hy; simp only [Finset.mem_union, Finset.mem_insert] at hy ⊢; tauto
    · have hxS : x ∈ S.val := hS (Finset.mem_insert_self x X)
      have h1 : X ⊆ S.val := (Finset.subset_insert x X).trans hS
      rw [mixed_tens hxX hxS h1 hS]
      refine hu S h1 ⟨?_, hP.2⟩
      intro y hy; have := hP.1 hy
      simp only [Finset.mem_union, Finset.mem_insert] at this ⊢; tauto
  · rintro ⟨h1, h2⟩ S hS hP
    by_cases hxS : x ∈ S.val
    · have hS' : insert x X ⊆ S.val := Finset.insert_subset hxS hS
      rw [← mixed_tens hxX hxS hS hS']
      refine h2 S hS' ⟨?_, hP.2⟩
      intro y hy; have := hP.1 hy
      simp only [Finset.mem_union, Finset.mem_insert] at this ⊢; tauto
    · refine h1 S hS ⟨?_, hP.2⟩
      intro y hy; have := hP.1 hy
      simp only [Finset.mem_union, Finset.mem_insert] at this ⊢
      have hyx : y ≠ x := fun e => hxS (e ▸ hy)
      tauto

/-- Extension spaces depend only on the states on the assigned set. -/
lemma ext_congr (Φ : Instance n k d) (G X : Finset (Fin n)) (φ ψ : States n d)
    (h : ∀ z ∈ G, φ z = ψ z) : ExtensionSpace Φ G X φ = ExtensionSpace Φ G X ψ := by
  rw [ext_eq_LP, ext_eq_LP]
  ext u
  simp only [mem_LP]
  have key : ∀ (S : Supports n k) (hS : X ⊆ S.val), S.val ⊆ G ∪ X →
      MixedTensor X S.val hS φ u = MixedTensor X S.val hS ψ u := by
    intro S hS hSG
    funext a
    simp only [MixedTensor, LinearMap.coe_mk, AddHom.coe_mk]
    congr 1
    refine Fintype.prod_congr _ _ (fun z => ?_)
    have hz := Finset.mem_sdiff.mp z.property
    have : z.val ∈ G := by
      have := hSG hz.1; simp only [Finset.mem_union] at this; tauto
    rw [h _ this]
  constructor
  · intro hu S hS hP; rw [← key S hS hP.1]; exact hu S hS hP
  · intro hu S hS hP; rw [key S hS hP.1]; exact hu S hS hP


lemma card_subsets_le {α : Type} [DecidableEq α] (U : Finset α) (p : ℕ) :
    (U.powerset.filter (fun T => T.card ≤ p)).card ≤ (U.card + 1) ^ p := by
  calc (U.powerset.filter (fun T => T.card ≤ p)).card
      ≤ ((Finset.range (p+1)).biUnion (fun r => U.powersetCard r)).card := by
        apply Finset.card_le_card
        intro T hT
        simp only [Finset.mem_filter, Finset.mem_powerset] at hT
        simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_powersetCard]
        exact ⟨T.card, by omega, hT.1, rfl⟩
    _ ≤ ∑ r ∈ Finset.range (p+1), (U.powersetCard r).card := Finset.card_biUnion_le
    _ = ∑ r ∈ Finset.range (p+1), U.card.choose r := by simp [Finset.card_powersetCard]
    _ ≤ (U.card + 1) ^ p := by
        rw [add_pow]
        apply Finset.sum_le_sum
        intro r hr
        have h1 := Nat.choose_le_pow U.card r
        have h2 : 1 ≤ p.choose r := Nat.choose_pos (by simp at hr; omega)
        simp only [one_pow, mul_one]
        nlinarith

/-- Number of supports containing a fixed nonempty set `Y`. -/
lemma card_supports_superset (Y : Finset (Fin n)) (hY : Y.Nonempty) :
    ((Finset.univ : Finset (Supports n k)).filter (fun S => Y ⊆ S.val)).card ≤
      n ^ (k - Y.card) := by
  classical
  set T := (Finset.univ \ Y).powerset.filter (fun T => T.card ≤ k - Y.card)
  have h1 : ((Finset.univ : Finset (Supports n k)).filter (fun S => Y ⊆ S.val)).card ≤ T.card := by
    apply Finset.card_le_card_of_injOn (fun S => S.val \ Y)
    · intro S hS
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hS
      simp only [T, Finset.coe_filter, Finset.mem_powerset, Set.mem_setOf_eq]
      refine ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ _) le_rfl, ?_⟩
      rw [Finset.card_sdiff_of_subset hS]
      have := S.property.2; omega
    · intro S hS S' hS' e
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_setOf_eq] at hS hS'
      apply Subtype.ext
      have e' : S.val \ Y = S'.val \ Y := e
      rw [← Finset.sdiff_union_of_subset hS, ← Finset.sdiff_union_of_subset hS', e']
  have h2 : T.card ≤ ((Finset.univ \ Y).card + 1) ^ (k - Y.card) := card_subsets_le _ _
  have h3 : (Finset.univ \ Y).card + 1 ≤ n := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
    have := hY.card_pos
    have : Y.card ≤ n := by
      calc Y.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ Y
        _ = n := by simp
    omega
  calc _ ≤ T.card := h1
    _ ≤ _ := h2
    _ ≤ n ^ (k - Y.card) := Nat.pow_le_pow_left h3 _

/-- Prefix of the ordered support, as a set. -/
def Fh (F : List (Fin n)) (h : ℕ) : Finset (Fin n) := (F.take h).toFinset

/-- Invariant (4) of Algorithm 2, together with the bookkeeping facts. -/
structure Inv (Φ : Instance n k d) (F : List (Fin n)) (φ : States n d) (h : ℕ)
    (G : Finset (Fin n)) (Del : Finset (Supports n k)) : Prop where
  pre : Fh F h ⊆ G
  post : ∀ x ∈ F.drop h, x ∉ G
  sat : ∀ S : Supports n k, S.val ⊆ G → S ∉ Del →
    (Φ.projector S).mulVec (ProductVector S.val φ) = 0
  meet : ∀ S ∈ Del, (S.val ∩ G).Nonempty
  ext : ∀ X : Finset (Fin n), X.Nonempty → Disjoint X G →
    LP Φ X (fun S => S.val ⊆ G ∪ X ∧ S ∉ Del) φ = ExtensionSpace Φ (Fh F h) X φ

lemma inv_init (Φ : Instance n k d) (F : List (Fin n)) (φ : States n d) (B : Finset (Fin n))
    (hBF : ∀ x ∈ F, x ∉ B) :
    Inv Φ F φ 0 B ((Finset.univ : Finset (Supports n k)).filter (fun S => ¬ Disjoint S.val B)) ∧
    (((Finset.univ : Finset (Supports n k)).filter (fun S => ¬ Disjoint S.val B)).card : ℝ) ≤
      B.card * (n : ℝ) ^ (k - 1) := by
  classical
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [Fh]
  · intro x hx; simpa using hBF x (by simpa using hx)
  · intro S hS hD
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hD
    exfalso
    obtain ⟨y, hy⟩ := S.property.1
    exact Finset.disjoint_left.mp hD hy (hS hy)
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact Finset.not_disjoint_iff_nonempty_inter.mp hS
  · intro X hX hXB
    rw [ext_eq_LP]
    apply LP_congr
    intro S hXS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Fh, List.take_zero,
      List.toFinset_nil, Finset.empty_union, and_true]
    constructor
    · rintro ⟨h1, h2⟩ y hy
      have := h1 hy
      rcases Finset.mem_union.mp this with h | h
      · exact absurd h (Finset.disjoint_left.mp h2 hy)
      · exact h
    · intro h
      refine ⟨h.trans Finset.subset_union_right, ?_⟩
      exact Finset.disjoint_of_subset_left h hXB
  · have hsub : (Finset.univ : Finset (Supports n k)).filter (fun S => ¬ Disjoint S.val B) ⊆
        B.biUnion (fun y => (Finset.univ : Finset (Supports n k)).filter
          (fun S => ({y} : Finset (Fin n)) ⊆ S.val)) := by
      intro S hS
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
      obtain ⟨y, hy⟩ := Finset.not_disjoint_iff_nonempty_inter.mp hS
      rw [Finset.mem_inter] at hy
      simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.singleton_subset_iff]
      exact ⟨y, hy.2, hy.1⟩
    have := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
    have h2 : ∑ y ∈ B, ((Finset.univ : Finset (Supports n k)).filter
          (fun S => ({y} : Finset (Fin n)) ⊆ S.val)).card ≤ ∑ y ∈ B, n ^ (k - 1) := by
      apply Finset.sum_le_sum
      intro y _
      simpa using card_supports_superset (k := k) ({y} : Finset (Fin n)) (by simp)
    have h3 := this.trans h2
    simp only [Finset.sum_const, smul_eq_mul] at h3
    exact_mod_cast h3

lemma potential_eq (Φ : Instance n k d) (L : List (Fin n)) (φ : States n d) :
    Potential Φ L φ = ∑ X ∈ (Finset.univ \ L.toFinset).powerset.filter
        (fun X => X.Nonempty ∧ X.card ≤ k - 1),
      (n : ℝ) ^ (k - X.card - 1) * Module.finrank ℂ (ExtensionSpace Φ L.toFinset X φ) := rfl

lemma ext_mono_insert (Φ : Instance n k d) (P X : Finset (Fin n)) (z : Fin n) (φ : States n d) :
    ExtensionSpace Φ (insert z P) X φ ≤ ExtensionSpace Φ P X φ := by
  rw [ext_eq_LP, ext_eq_LP]
  apply LP_anti
  intro S _ hS
  refine ⟨hS.1.trans ?_, trivial⟩
  intro y hy; simp only [Finset.mem_union, Finset.mem_insert] at hy ⊢; tauto

/-- The splitting step transported along the invariant. -/
lemma split_ext (Φ : Instance n k d) (G P0 X : Finset (Fin n)) (z : Fin n) (hzX : z ∉ X)
    (Q : Supports n k → Prop) (φ : States n d)
    (eX : LP Φ X (fun S => S.val ⊆ G ∪ X ∧ Q S) φ = ExtensionSpace Φ P0 X φ)
    (eXz : LP Φ (insert z X) (fun S => S.val ⊆ G ∪ insert z X ∧ Q S) φ =
      ExtensionSpace Φ P0 (insert z X) φ) :
    LP Φ X (fun S => S.val ⊆ insert z G ∪ X ∧ Q S) φ =
      ExtensionSpace Φ (insert z P0) X φ := by
  ext u
  rw [mem_split Φ G X z hzX Q φ u, eX, eXz, ext_eq_LP, ext_eq_LP, ext_eq_LP,
    mem_split Φ P0 X z hzX (fun _ => True) φ u]

noncomputable def Xset (Φ : Instance n k d) (F : List (Fin n)) (φ : States n d) (h : ℕ)
    (z : Fin n) (G : Finset (Fin n)) : Finset (Finset (Fin n)) := by
  classical
  exact (Finset.univ \ insert z G).powerset.filter (fun X => X.Nonempty ∧ X.card ≤ k - 1 ∧
    ExtensionSpace Φ (insert z (Fh F h)) X φ ≠ ExtensionSpace Φ (Fh F h) X φ)

lemma mem_Xset (Φ : Instance n k d) (F : List (Fin n)) (φ : States n d) (h : ℕ)
    (z : Fin n) (G X : Finset (Fin n)) :
    X ∈ Xset Φ F φ h z G ↔ X ⊆ Finset.univ \ insert z G ∧ X.Nonempty ∧ X.card ≤ k - 1 ∧
      ExtensionSpace Φ (insert z (Fh F h)) X φ ≠ ExtensionSpace Φ (Fh F h) X φ := by
  classical
  simp [Xset]

lemma drop_ge (Φ : Instance n k d) (F : List (Fin n)) (φ : States n d) (h : ℕ)
    (z : Fin n) (G : Finset (Fin n)) (hP : Fh F h ⊆ G) :
    ∑ X ∈ Xset Φ F φ h z G, (n : ℝ) ^ (k - X.card - 1) ≤ ExactDrop Φ (F.take h) φ z (φ z) := by
  classical
  have hL : (F.take h ++ [z]).toFinset = insert z (Fh F h) := by
    ext y; simp [Fh]
  unfold ExactDrop
  rw [Function.update_eq_self, potential_eq, potential_eq, hL]
  set P0 := Fh F h
  have hP0 : (F.take h).toFinset = P0 := rfl
  rw [hP0]
  set A0 := (Finset.univ \ P0).powerset.filter (fun X => X.Nonempty ∧ X.card ≤ k - 1)
  set A1 := (Finset.univ \ insert z P0).powerset.filter (fun X => X.Nonempty ∧ X.card ≤ k - 1)
  set f0 : Finset (Fin n) → ℝ := fun X =>
    (n : ℝ) ^ (k - X.card - 1) * Module.finrank ℂ (ExtensionSpace Φ P0 X φ)
  set f1 : Finset (Fin n) → ℝ := fun X =>
    (n : ℝ) ^ (k - X.card - 1) * Module.finrank ℂ (ExtensionSpace Φ (insert z P0) X φ)
  have hA : A1 ⊆ A0 := by
    intro X hX
    simp only [A0, A1, Finset.mem_filter, Finset.mem_powerset] at hX ⊢
    refine ⟨hX.1.trans ?_, hX.2⟩
    intro y hy; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert] at hy ⊢
    tauto
  have hdim : ∀ X, Module.finrank ℂ (ExtensionSpace Φ (insert z P0) X φ) ≤
      Module.finrank ℂ (ExtensionSpace Φ P0 X φ) :=
    fun X => Submodule.finrank_mono (ext_mono_insert Φ P0 X z φ)
  have hterm : ∀ X, 0 ≤ f0 X - f1 X := by
    intro X
    simp only [f0, f1, ← mul_sub]
    apply mul_nonneg (by positivity)
    have := hdim X
    rw [sub_nonneg]; exact_mod_cast this
  have h1 : ∑ X ∈ A1, f0 X ≤ ∑ X ∈ A0, f0 X :=
    Finset.sum_le_sum_of_subset_of_nonneg hA (fun X _ _ => by positivity)
  have hXA : Xset Φ F φ h z G ⊆ A1 := by
    intro X hX
    rw [mem_Xset] at hX
    simp only [A1, Finset.mem_filter, Finset.mem_powerset]
    refine ⟨hX.1.trans ?_, hX.2.1, hX.2.2.1⟩
    intro y hy; simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert] at hy ⊢
    intro h'; rcases h' with h' | h'
    · exact hy (Or.inl h')
    · exact hy (Or.inr (hP h'))
  have h2 : ∑ X ∈ Xset Φ F φ h z G, (f0 X - f1 X) ≤ ∑ X ∈ A1, (f0 X - f1 X) :=
    Finset.sum_le_sum_of_subset_of_nonneg hXA (fun X _ _ => hterm X)
  have h3 : ∑ X ∈ Xset Φ F φ h z G, (n : ℝ) ^ (k - X.card - 1) ≤
      ∑ X ∈ Xset Φ F φ h z G, (f0 X - f1 X) := by
    apply Finset.sum_le_sum
    intro X hX
    rw [mem_Xset] at hX
    have hlt : ExtensionSpace Φ (insert z P0) X φ < ExtensionSpace Φ P0 X φ :=
      lt_of_le_of_ne (ext_mono_insert Φ P0 X z φ) hX.2.2.2
    have := Submodule.finrank_lt_finrank_of_lt hlt
    simp only [f0, f1, ← mul_sub]
    have h4 : (1 : ℝ) ≤ (Module.finrank ℂ (ExtensionSpace Φ P0 X φ) : ℝ) -
        Module.finrank ℂ (ExtensionSpace Φ (insert z P0) X φ) := by
      have : (Module.finrank ℂ (ExtensionSpace Φ (insert z P0) X φ) : ℝ) + 1 ≤
          Module.finrank ℂ (ExtensionSpace Φ P0 X φ) := by exact_mod_cast this
      linarith
    have h5 : (0 : ℝ) ≤ (n : ℝ) ^ (k - X.card - 1) := by positivity
    nlinarith
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib] at h2
  rw [Finset.sum_sub_distrib] at h3
  show _ ≤ A0.sum f0 - A1.sum f1
  linarith

lemma step_witness (Φ : Instance n k d) (F : List (Fin n)) (φ : States n d) {h : ℕ}
    {G : Finset (Fin n)} {Del : Finset (Supports n k)} (hI : Inv Φ F φ h G Del)
    (z : Fin n) (hzG : z ∉ G) (hzF : z ∉ F)
    (hc : vecOf z (φ z) ∈ ExtensionSpace Φ (Fh F h) {z} φ) :
    ∃ Del' : Finset (Supports n k), Inv Φ F φ h (insert z G) Del' ∧
      (Del'.card : ℝ) ≤ Del.card + ExactDrop Φ (F.take h) φ z (φ z) := by
  classical
  set P0 := Fh F h
  set XS := Xset Φ F φ h z G
  let D : Finset (Fin n) → Finset (Supports n k) := fun X =>
    (Finset.univ : Finset (Supports n k)).filter
      (fun S => insert z X ⊆ S.val ∧ S.val ⊆ insert z G ∪ X)
  have hD : ∀ X S, S ∈ D X ↔ insert z X ⊆ S.val ∧ S.val ⊆ insert z G ∪ X := by
    intro X S; simp [D]
  -- K2 for every admissible X
  have K2 : ∀ X : Finset (Fin n), X.Nonempty → Disjoint X (insert z G) →
      LP Φ X (fun S => S.val ⊆ insert z G ∪ X ∧ S ∉ Del) φ =
        ExtensionSpace Φ (insert z P0) X φ := by
    intro X hX hXd
    have hzX : z ∉ X := fun hz => Finset.disjoint_left.mp hXd hz (Finset.mem_insert_self z G)
    have hXG : Disjoint X G := Finset.disjoint_of_subset_right (Finset.subset_insert z G) hXd
    apply split_ext Φ G P0 X z hzX _ φ (hI.ext X hX hXG)
    apply hI.ext _ (Finset.insert_nonempty z X)
    rw [Finset.disjoint_insert_left]; exact ⟨hzG, hXG⟩
  refine ⟨Del ∪ XS.biUnion D, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · exact hI.pre.trans (Finset.subset_insert z G)
  · intro x hx hxG
    rcases Finset.mem_insert.mp hxG with e | e
    · exact hzF (e ▸ List.mem_of_mem_drop hx)
    · exact hI.post x hx e
  · intro S hS hSD
    have hSD1 : S ∉ Del := fun h' => hSD (Finset.mem_union_left _ h')
    by_cases hzS : z ∈ S.val
    · have e1 := hI.ext {z} (Finset.singleton_nonempty z)
        (Finset.disjoint_singleton_left.mpr hzG)
      have hm : vecOf z (φ z) ∈ LP Φ {z} (fun S => S.val ⊆ G ∪ {z} ∧ S ∉ Del) φ := by
        rw [e1]; exact hc
      rw [mem_LP] at hm
      have hzS' : ({z} : Finset (Fin n)) ⊆ S.val := Finset.singleton_subset_iff.mpr hzS
      have := hm S hzS' ⟨?_, hSD1⟩
      · rwa [mixed_vecOf hzS] at this
      · intro y hy; have := hS hy
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
    · exact hI.sat S ((Finset.subset_insert_iff_of_notMem hzS).mp hS) hSD1
  · intro S hS
    rcases Finset.mem_union.mp hS with h' | h'
    · obtain ⟨y, hy⟩ := hI.meet S h'
      exact ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
        Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).2⟩⟩
    · obtain ⟨X, -, hSX⟩ := Finset.mem_biUnion.mp h'
      have := ((hD X S).mp hSX).1 (Finset.mem_insert_self z X)
      exact ⟨z, Finset.mem_inter.mpr ⟨this, Finset.mem_insert_self z G⟩⟩
  · intro X hX hXd
    have hzX : z ∉ X := fun hz => Finset.disjoint_left.mp hXd hz (Finset.mem_insert_self z G)
    have hXG : Disjoint X G := Finset.disjoint_of_subset_right (Finset.subset_insert z G) hXd
    have hXsub : X ⊆ Finset.univ \ insert z G := by
      intro y hy
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      exact Finset.disjoint_left.mp hXd hy
    by_cases hXX : X ∈ XS
    · rw [← hI.ext X hX hXG]
      apply LP_congr
      intro S hXS
      constructor
      · rintro ⟨h1, h2⟩
        have hzS : z ∉ S.val := by
          intro hzS
          apply h2
          apply Finset.mem_union_right
          exact Finset.mem_biUnion.mpr ⟨X, hXX, (hD X S).mpr ⟨Finset.insert_subset hzS hXS, h1⟩⟩
        refine ⟨?_, fun h' => h2 (Finset.mem_union_left _ h')⟩
        intro y hy
        have := h1 hy
        simp only [Finset.mem_union, Finset.mem_insert] at this ⊢
        have : y ≠ z := fun e => hzS (e ▸ hy)
        tauto
      · rintro ⟨h1, h2⟩
        refine ⟨h1.trans (Finset.union_subset_union (Finset.subset_insert z G) le_rfl), ?_⟩
        intro h'
        rcases Finset.mem_union.mp h' with h' | h'
        · exact h2 h'
        · obtain ⟨X', -, hSX⟩ := Finset.mem_biUnion.mp h'
          have hz := ((hD X' S).mp hSX).1 (Finset.mem_insert_self z X')
          have := h1 hz
          rcases Finset.mem_union.mp this with h'' | h''
          · exact hzG h''
          · exact hzX h''
    · have e1 : LP Φ X (fun S => S.val ⊆ insert z G ∪ X ∧ S ∉ Del ∪ XS.biUnion D) φ =
          LP Φ X (fun S => S.val ⊆ insert z G ∪ X ∧ S ∉ Del) φ := by
        apply LP_congr
        intro S hXS
        constructor
        · rintro ⟨h1, h2⟩; exact ⟨h1, fun h' => h2 (Finset.mem_union_left _ h')⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, ?_⟩
          intro h'
          rcases Finset.mem_union.mp h' with h' | h'
          · exact h2 h'
          · obtain ⟨X', hX', hSX⟩ := Finset.mem_biUnion.mp h'
            obtain ⟨hS1, hS2⟩ := (hD X' S).mp hSX
            have hX'sub := ((mem_Xset Φ F φ h z G X').mp hX').1
            have : X' = X := by
              ext y
              constructor
              · intro hy
                have h3 := h1 (hS1 (Finset.mem_insert_of_mem hy))
                have h4 := hX'sub hy
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h4
                rcases Finset.mem_union.mp h3 with h5 | h5
                · exact absurd h5 h4
                · exact h5
              · intro hy
                have h3 := hS2 (hXS hy)
                have h4 := hXsub hy
                simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at h4
                rcases Finset.mem_union.mp h3 with h5 | h5
                · exact absurd h5 h4
                · exact h5
            exact hXX (this ▸ hX')
      rw [e1, K2 X hX hXd]
      by_cases hc' : X.card ≤ k - 1
      · by_contra hne
        exact hXX ((mem_Xset Φ F φ h z G X).mpr ⟨hXsub, hX, hc', hne⟩)
      · rw [ext_eq_LP, ext_eq_LP]
        apply LP_congr
        intro S hXS
        have hzS : z ∉ S.val := by
          intro hzS
          have h1 : (insert z X).card ≤ S.val.card :=
            Finset.card_le_card (Finset.insert_subset hzS hXS)
          rw [Finset.card_insert_of_notMem hzX] at h1
          have := S.property.2
          omega
        constructor
        · rintro ⟨h1, -⟩
          refine ⟨?_, trivial⟩
          intro y hy
          have := h1 hy
          simp only [Finset.mem_union, Finset.mem_insert] at this ⊢
          have : y ≠ z := fun e => hzS (e ▸ hy)
          tauto
        · rintro ⟨h1, -⟩
          exact ⟨h1.trans (Finset.union_subset_union (Finset.subset_insert z _) le_rfl), trivial⟩
  · -- cost
    have hc1 : ((Del ∪ XS.biUnion D).card : ℝ) ≤ Del.card + ∑ X ∈ XS, ((D X).card : ℝ) := by
      have := (Finset.card_union_le Del (XS.biUnion D)).trans
        (Nat.add_le_add_left Finset.card_biUnion_le _)
      exact_mod_cast this
    have hc2 : ∑ X ∈ XS, ((D X).card : ℝ) ≤ ∑ X ∈ XS, (n : ℝ) ^ (k - X.card - 1) := by
      apply Finset.sum_le_sum
      intro X hX
      have hzX : z ∉ X := by
        have := ((mem_Xset Φ F φ h z G X).mp hX).1
        intro hz; have := this hz; simp at this
      have h1 : D X ⊆ (Finset.univ : Finset (Supports n k)).filter
          (fun S => insert z X ⊆ S.val) := by
        intro S hS
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ((hD X S).mp hS).1
      have h2 := (Finset.card_le_card h1).trans
        (card_supports_superset (k := k) (insert z X) (Finset.insert_nonempty z X))
      rw [Finset.card_insert_of_notMem hzX] at h2
      have h3 : k - (X.card + 1) = k - X.card - 1 := by omega
      rw [h3] at h2
      exact_mod_cast h2
    have hc3 := drop_ge Φ F φ h z G hI.pre
    linarith

lemma step_F (Φ : Instance n k d) (F : List (Fin n)) (φ : States n d) {h : ℕ}
    {G : Finset (Fin n)} {Del : Finset (Supports n k)} (hI : Inv Φ F φ h G Del)
    (hh : h < F.length) (hnd : F.Nodup)
    (hloc : ∀ S : Supports n k, S.val ⊆ F.toFinset →
      (Φ.projector S).mulVec (ProductVector S.val φ) = 0) :
    Inv Φ F φ (h + 1) (insert F[h] G) Del := by
  classical
  set x := F[h]
  have hdrop : F.drop h = x :: F.drop (h + 1) := List.drop_eq_getElem_cons hh
  have hxG : x ∉ G := hI.post x (by rw [hdrop]; exact List.mem_cons_self)
  have hnotin : x ∉ F.drop (h + 1) := by
    have := hnd.sublist (List.drop_sublist h F)
    rw [hdrop] at this
    exact (List.nodup_cons.mp this).1
  have hFh : Fh F (h + 1) = insert x (Fh F h) := by
    ext y; simp only [Fh, List.mem_toFinset, Finset.mem_insert]
    rw [List.take_succ_eq_append_getElem hh, List.mem_append, List.mem_singleton]; tauto
  have hxF : x ∈ F := List.getElem_mem hh
  have hFhF : Fh F h ⊆ F.toFinset := by
    intro y hy; simp only [Fh, List.mem_toFinset] at hy ⊢; exact List.mem_of_mem_take hy
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [hFh]; exact Finset.insert_subset_insert x hI.pre
  · intro y hy hyG
    rcases Finset.mem_insert.mp hyG with e | e
    · exact hnotin (e ▸ hy)
    · exact hI.post y (by rw [hdrop]; exact List.mem_cons_of_mem _ hy) e
  · intro S hS hSD
    by_cases hxS : x ∈ S.val
    · have hc : vecOf x (φ x) ∈ ExtensionSpace Φ (Fh F h) {x} φ := by
        rw [ext_eq_LP, mem_LP]
        intro S' hS' hP
        have hxS' : x ∈ S'.val := Finset.singleton_subset_iff.mp hS'
        rw [mixed_vecOf hxS']
        apply hloc
        intro y hy
        have := hP.1 hy
        rcases Finset.mem_union.mp this with h' | h'
        · exact hFhF h'
        · rw [Finset.mem_singleton.mp h']; exact List.mem_toFinset.mpr hxF
      have e1 := hI.ext {x} (Finset.singleton_nonempty x) (Finset.disjoint_singleton_left.mpr hxG)
      have hm : vecOf x (φ x) ∈ LP Φ {x} (fun S => S.val ⊆ G ∪ {x} ∧ S ∉ Del) φ := by
        rw [e1]; exact hc
      rw [mem_LP] at hm
      have hxS' : ({x} : Finset (Fin n)) ⊆ S.val := Finset.singleton_subset_iff.mpr hxS
      have := hm S hxS' ⟨?_, hSD⟩
      · rwa [mixed_vecOf hxS] at this
      · intro y hy; have := hS hy
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at this ⊢; tauto
    · exact hI.sat S ((Finset.subset_insert_iff_of_notMem hxS).mp hS) hSD
  · intro S hS
    obtain ⟨y, hy⟩ := hI.meet S hS
    exact ⟨y, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hy).1,
      Finset.mem_insert_of_mem (Finset.mem_inter.mp hy).2⟩⟩
  · intro X hX hXd
    have hxX : x ∉ X := fun hz => Finset.disjoint_left.mp hXd hz (Finset.mem_insert_self x G)
    have hXG : Disjoint X G := Finset.disjoint_of_subset_right (Finset.subset_insert x G) hXd
    rw [hFh]
    apply split_ext Φ G (Fh F h) X x hxX _ φ (hI.ext X hX hXG)
    apply hI.ext _ (Finset.insert_nonempty x X)
    rw [Finset.disjoint_insert_left]; exact ⟨hxG, hXG⟩

lemma stage (Φ : Instance n k d) (F : List (Fin n)) (φ : States n d) {h : ℕ}
    {G : Finset (Fin n)} {Del : Finset (Supports n k)} (hI : Inv Φ F φ h G Del)
    (C : Finset (Fin n)) (hCG : Disjoint C G) (hCF : ∀ y ∈ C, y ∉ F)
    (hc : ∀ y ∈ C, vecOf y (φ y) ∈ ExtensionSpace Φ (Fh F h) {y} φ) :
    ∃ Del' : Finset (Supports n k), Inv Φ F φ h (G ∪ C) Del' ∧
      (Del'.card : ℝ) ≤ Del.card + ∑ y ∈ C, ExactDrop Φ (F.take h) φ y (φ y) := by
  classical
  induction C using Finset.induction_on with
  | empty => exact ⟨Del, by simpa using hI, by simp⟩
  | insert z C hz ih =>
    obtain ⟨D1, hI1, hc1⟩ := ih (Finset.disjoint_of_subset_left (Finset.subset_insert z C) hCG)
      (fun y hy => hCF y (Finset.mem_insert_of_mem hy))
      (fun y hy => hc y (Finset.mem_insert_of_mem hy))
    have hzG : z ∉ G ∪ C := by
      intro h'
      rcases Finset.mem_union.mp h' with h' | h'
      · exact Finset.disjoint_left.mp hCG (Finset.mem_insert_self z C) h'
      · exact hz h'
    obtain ⟨D2, hI2, hc2⟩ := step_witness Φ F φ hI1 z hzG (hCF z (Finset.mem_insert_self z C))
      (hc z (Finset.mem_insert_self z C))
    refine ⟨D2, by rw [Finset.union_insert]; exact hI2, ?_⟩
    rw [Finset.sum_insert hz]
    linarith

/-- The construction of Algorithm 2: a global product state violating only deleted supports. -/
lemma construct (Φ : Instance n k d) (F : List (Fin n)) (φ : States n d) (hnd : F.Nodup)
    (hloc : ∀ S : Supports n k, S.val ⊆ F.toFinset →
      (Φ.projector S).mulVec (ProductVector S.val φ) = 0)
    (B : Finset (Fin n)) (hBF : ∀ x ∈ F, x ∉ B) (t : Fin n → ℕ)
    (ht : ∀ y, y ∉ F → y ∉ B → t y ≤ F.length)
    (hc : ∀ y, y ∉ F → y ∉ B → vecOf y (φ y) ∈ ExtensionSpace Φ (Fh F (t y)) {y} φ) :
    ∃ Del : Finset (Supports n k),
      (∀ S : Supports n k, S ∉ Del → (Φ.projector S).mulVec (ProductVector S.val φ) = 0) ∧
      (Del.card : ℝ) ≤ B.card * (n : ℝ) ^ (k - 1) +
        ∑ y ∈ (Finset.univ.filter (fun y => y ∉ F ∧ y ∉ B)),
          ExactDrop Φ (F.take (t y)) φ y (φ y) := by
  classical
  set W := (Finset.univ : Finset (Fin n)).filter (fun y => y ∉ F ∧ y ∉ B) with hW
  have hWm : ∀ y, y ∈ W ↔ y ∉ F ∧ y ∉ B := by intro y; simp [W]
  let Gend : ℕ → Finset (Fin n) := fun h => B ∪ W.filter (fun y => t y ≤ h) ∪ Fh F h
  let cost : ℕ → ℝ := fun h => B.card * (n : ℝ) ^ (k - 1) +
    ∑ y ∈ W.filter (fun y => t y ≤ h), ExactDrop Φ (F.take (t y)) φ y (φ y)
  have claim : ∀ h, h ≤ F.length → ∃ Del : Finset (Supports n k),
      Inv Φ F φ h (Gend h) Del ∧ (Del.card : ℝ) ≤ cost h := by
    intro h
    induction h with
    | zero =>
      intro _
      obtain ⟨hI0, hc0⟩ := inv_init Φ F φ B hBF
      have hdisj : Disjoint (W.filter (fun y => t y ≤ 0)) B := by
        rw [Finset.disjoint_left]; intro y hy hyB
        simp only [Finset.mem_filter, hWm] at hy; exact hy.1.2 hyB
      obtain ⟨D, hI, hcD⟩ := stage Φ F φ hI0 (W.filter (fun y => t y ≤ 0)) hdisj
        (fun y hy => by simp only [Finset.mem_filter, hWm] at hy; exact hy.1.1)
        (fun y hy => by
          simp only [Finset.mem_filter, hWm] at hy
          have := hc y hy.1.1 hy.1.2; rwa [show t y = 0 by omega] at this)
      have e : B ∪ W.filter (fun y => t y ≤ 0) = Gend 0 := by
        simp [Gend, Fh]
      rw [e] at hI
      refine ⟨D, hI, ?_⟩
      have : ∑ y ∈ W.filter (fun y => t y ≤ 0), ExactDrop Φ (F.take 0) φ y (φ y) =
          ∑ y ∈ W.filter (fun y => t y ≤ 0), ExactDrop Φ (F.take (t y)) φ y (φ y) := by
        apply Finset.sum_congr rfl
        intro y hy; simp only [Finset.mem_filter] at hy; rw [show t y = 0 by omega]
      simp only [cost]; linarith
    | succ h ih =>
      intro hh
      obtain ⟨D, hI, hcD⟩ := ih (by omega)
      have hI1 := step_F Φ F φ hI (by omega) hnd hloc
      set C := W.filter (fun y => t y = h + 1)
      have hdisj : Disjoint C (insert F[h] (Gend h)) := by
        rw [Finset.disjoint_left]; intro y hy hyG
        simp only [C, Finset.mem_filter, hWm] at hy
        simp only [Gend, Finset.mem_insert, Finset.mem_union, Finset.mem_filter, hWm, Fh,
          List.mem_toFinset] at hyG
        rcases hyG with e | ((e | e) | e)
        · exact hy.1.1 (e ▸ List.getElem_mem _)
        · exact hy.1.2 e
        · omega
        · exact hy.1.1 (List.mem_of_mem_take e)
      obtain ⟨D2, hI2, hc2⟩ := stage Φ F φ hI1 C hdisj
        (fun y hy => by simp only [C, Finset.mem_filter, hWm] at hy; exact hy.1.1)
        (fun y hy => by
          simp only [C, Finset.mem_filter, hWm] at hy
          have := hc y hy.1.1 hy.1.2; rwa [hy.2] at this)
      have hFh : Fh F (h + 1) = insert F[h] (Fh F h) := by
        ext y; simp only [Fh, List.mem_toFinset, Finset.mem_insert]
        rw [List.take_succ_eq_append_getElem (by omega), List.mem_append, List.mem_singleton]
        tauto
      have e : insert F[h] (Gend h) ∪ C = Gend (h + 1) := by
        simp only [Gend, hFh, C]
        ext y
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter]
        constructor
        · rintro ((e | ((e | e) | e)) | e)
          · exact Or.inr (Or.inl e)
          · exact Or.inl (Or.inl e)
          · exact Or.inl (Or.inr ⟨e.1, by omega⟩)
          · exact Or.inr (Or.inr e)
          · exact Or.inl (Or.inr ⟨e.1, by omega⟩)
        · rintro ((e | e) | (e | e))
          · exact Or.inl (Or.inr (Or.inl (Or.inl e)))
          · by_cases ht' : t y ≤ h
            · exact Or.inl (Or.inr (Or.inl (Or.inr ⟨e.1, ht'⟩)))
            · exact Or.inr ⟨e.1, by omega⟩
          · exact Or.inl (Or.inl e)
          · exact Or.inl (Or.inr (Or.inr e))
      rw [e] at hI2
      refine ⟨D2, hI2, ?_⟩
      have hsplit : W.filter (fun y => t y ≤ h + 1) = W.filter (fun y => t y ≤ h) ∪ C := by
        ext y; simp only [C, Finset.mem_union, Finset.mem_filter]
        by_cases hy : y ∈ W <;> simp [hy] <;> omega
      have hdj : Disjoint (W.filter (fun y => t y ≤ h)) C := by
        rw [Finset.disjoint_left]; intro y h1 h2
        simp only [C, Finset.mem_filter] at h1 h2; omega
      have hsum : ∑ y ∈ C, ExactDrop Φ (F.take (h + 1)) φ y (φ y) =
          ∑ y ∈ C, ExactDrop Φ (F.take (t y)) φ y (φ y) := by
        apply Finset.sum_congr rfl
        intro y hy; simp only [C, Finset.mem_filter] at hy; rw [hy.2]
      simp only [cost] at hcD ⊢
      rw [hsplit, Finset.sum_union hdj]
      linarith
  obtain ⟨D, hI, hcD⟩ := claim F.length le_rfl
  have hG : Gend F.length = Finset.univ := by
    ext y
    simp only [Gend, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, iff_true, Fh,
      List.take_length, List.mem_toFinset, hWm]
    by_cases hyF : y ∈ F
    · exact Or.inr hyF
    · by_cases hyB : y ∈ B
      · exact Or.inl (Or.inl hyB)
      · exact Or.inl (Or.inr ⟨⟨hyF, hyB⟩, ht y hyF hyB⟩)
  rw [hG] at hI
  refine ⟨D, fun S hS => hI.sat S (Finset.subset_univ _) hS, ?_⟩
  have hWW : W.filter (fun y => t y ≤ F.length) = W := by
    apply Finset.filter_true_of_mem
    intro y hy; rw [hWm] at hy; exact ht y hy.1 hy.2
  simp only [cost, hWW] at hcD
  exact hcD

lemma tau_succ (i : ℕ) : Tau (i + 1) = Tau i / 2 := by
  unfold Tau; rw [pow_succ]; ring

lemma tau_nonneg (i : ℕ) : 0 ≤ Tau i := by unfold Tau; positivity

lemma tau_geo (a J : ℕ) (haJ : a ≤ J) : Tau J + ∑ i ∈ Finset.Ioc a J, Tau i = Tau a := by
  induction J, haJ using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ioc_succ_top hm, tau_succ]
    linarith

lemma tau_scale_le (ε : ℝ) (hε : 0 < ε) : Tau (ScaleCount ε) ≤ ε / 16 := by
  unfold Tau ScaleCount
  set J := ⌈Real.log (16 / ε) / Real.log 2⌉₊
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : Real.log (16 / ε) ≤ J * Real.log 2 :=
    (div_le_iff₀ hl2).mp (Nat.le_ceil _)
  have h2 : 16 / ε ≤ (2 : ℝ) ^ J := by
    have hpos : 0 < (16 / ε) := by positivity
    rw [← Real.log_le_log_iff hpos (by positivity), Real.log_pow]
    exact h1
  rw [inv_pow]
  have h3 : 0 < (2 : ℝ) ^ J := by positivity
  rw [inv_le_iff_one_le_mul₀ h3]
  rw [div_le_iff₀ hε] at h2
  linarith

lemma mem_badSet (Φ : Instance n k d) (F : List (Fin n)) (ψ : States n d) (i : ℕ) (y : Fin n) :
    y ∈ BadSet Φ F ψ i ↔ y ∉ F ∧ ∀ t ≤ F.length, ∀ v : Fin d → ℂ,
      Compatible Φ (F.take t) ψ y v → Tau i * (n : ℝ) ^ (k - 1) ≤ ExactDrop Φ (F.take t) ψ y v := by
  unfold BadSet; simp

lemma pot_congr (Φ : Instance n k d) (L : List (Fin n)) (φ ψ : States n d)
    (h : ∀ z ∈ L.toFinset, φ z = ψ z) : Potential Φ L φ = Potential Φ L ψ := by
  rw [potential_eq, potential_eq]
  apply Finset.sum_congr rfl
  intro X _
  rw [ext_congr Φ _ X φ ψ h]

lemma drop_congr (Φ : Instance n k d) (L : List (Fin n)) (φ ψ : States n d) (y : Fin n)
    (v : Fin d → ℂ) (h : ∀ z ∈ L.toFinset, φ z = ψ z) :
    ExactDrop Φ L φ y v = ExactDrop Φ L ψ y v := by
  unfold ExactDrop
  rw [pot_congr Φ L φ ψ h, pot_congr Φ (L ++ [y]) (Function.update φ y v) (Function.update ψ y v)]
  intro z hz
  by_cases hzy : z = y
  · subst hzy; simp
  · rw [Function.update_of_ne hzy, Function.update_of_ne hzy]
    apply h
    simp only [List.toFinset_append, Finset.mem_union, List.mem_toFinset, List.mem_singleton] at hz ⊢
    tauto

end WD

end DenseProdQSAT.Testing

open DenseProdQSAT.Testing in
theorem solution {n k d : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (hd : 1 ≤ d)
    (Φ : Instance n k d) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfar : EpsilonFar Φ ε) (F : List (Fin n)) (ψ : States n d)
    (hA : IsLocal Φ F ψ) :
    15 * ε * n / 16 ≤ ∑ i ∈ Finset.Icc 1 (ScaleCount ε),
      Tau i * (BadSet Φ F ψ i).card := by
  classical
  set J := ScaleCount ε with hJ
  set R : ℕ → Finset (Fin n) := fun i => BadSet Φ F ψ i with hR
  set w : Fin n → ℝ := fun y =>
    Tau J + ∑ i ∈ Finset.Icc 1 J, (if y ∈ R i then Tau i else 0) with hw
  set B := (Finset.univ : Finset (Fin n)).filter (fun y => y ∉ F ∧ ∀ i ∈ Finset.Icc 1 J, y ∈ R i)
    with hB
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hnk : (0 : ℝ) ≤ (n : ℝ) ^ (k - 1) := by positivity
  -- a unit vector
  let e0 : Fin d → ℂ := Pi.single ⟨0, hd⟩ 1
  have he0 : UnitState e0 := by
    unfold UnitState
    rw [Finset.sum_eq_single ⟨0, hd⟩]
    · simp [e0]
    · intro j _ hj; simp [e0, hj]
    · simp
  have key : ∀ y : Fin n, ∃ p : ℕ × (Fin d → ℂ), UnitState p.2 ∧ (y ∉ F → y ∉ B →
      p.1 ≤ F.length ∧ Compatible Φ (F.take p.1) ψ y p.2 ∧
      ExactDrop Φ (F.take p.1) ψ y p.2 < w y * (n : ℝ) ^ (k - 1)) := by
    intro y
    by_cases hyF : y ∈ F
    · exact ⟨(0, e0), he0, fun h => absurd hyF h⟩
    by_cases hyB : y ∈ B
    · exact ⟨(0, e0), he0, fun _ h => absurd hyB h⟩
    have hex : ∃ i ∈ Finset.Icc 1 J, y ∉ R i := by
      by_contra hcon
      push Not at hcon
      exact hyB (by simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨hyF, hcon⟩)
    set I := (Finset.Icc 1 J).filter (fun i => y ∉ R i)
    have hIne : I.Nonempty := by
      obtain ⟨i, hi, hiR⟩ := hex; exact ⟨i, by simp [I, hi, hiR]⟩
    set i0 := I.max' hIne
    have hi0 : i0 ∈ I := I.max'_mem hIne
    simp only [I, Finset.mem_filter] at hi0
    have hnotR := hi0.2
    simp only [R, mem_badSet] at hnotR
    push Not at hnotR
    obtain ⟨t, ht, v, hv, hlt⟩ := hnotR hyF
    refine ⟨(t, v), hv.1, fun _ _ => ⟨ht, hv, ?_⟩⟩
    have hw0 : Tau i0 ≤ w y := by
      have hi0J : i0 ≤ J := (Finset.mem_Icc.mp hi0.1).2
      rw [← tau_geo i0 J hi0J]
      simp only [w]
      have hsub : Finset.Ioc i0 J ⊆ Finset.Icc 1 J := by
        intro i hi
        simp only [Finset.mem_Ioc, Finset.mem_Icc] at hi ⊢
        have := (Finset.mem_Icc.mp hi0.1).1
        omega
      have : ∑ i ∈ Finset.Ioc i0 J, Tau i =
          ∑ i ∈ Finset.Ioc i0 J, (if y ∈ R i then Tau i else 0) := by
        apply Finset.sum_congr rfl
        intro i hi
        have hyR : y ∈ R i := by
          by_contra hyR
          have hiI : i ∈ I := by
            simp only [I, Finset.mem_filter]; exact ⟨hsub hi, hyR⟩
          have := I.le_max' i hiI
          simp only [Finset.mem_Ioc] at hi
          omega
        simp [hyR]
      rw [this]
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub
        (f := fun i => if y ∈ R i then Tau i else 0)
        (fun i _ _ => by split_ifs <;> simp [tau_nonneg])
      linarith
    calc ExactDrop Φ (F.take t) ψ y v < Tau i0 * (n : ℝ) ^ (k - 1) := hlt
      _ ≤ w y * (n : ℝ) ^ (k - 1) := mul_le_mul_of_nonneg_right hw0 hnk
  choose g hg using key
  set φ : States n d := fun y => if y ∈ F then ψ y else (g y).2 with hφ
  set t : Fin n → ℕ := fun y => (g y).1
  have hφF : ∀ z ∈ F, φ z = ψ z := fun z hz => by simp [φ, hz]
  have hφF' : ∀ (h : ℕ), ∀ z ∈ (F.take h).toFinset, φ z = ψ z := by
    intro h z hz
    exact hφF z (List.mem_of_mem_take (List.mem_toFinset.mp hz))
  have hunit : ∀ x, UnitState (φ x) := by
    intro x
    by_cases hx : x ∈ F
    · rw [hφF x hx]; exact hA.2.1 x (List.mem_toFinset.mpr hx)
    · simp only [φ, hx, if_false]; exact (hg x).1
  have hloc : ∀ S : Supports n k, S.val ⊆ F.toFinset →
      (Φ.projector S).mulVec (ProductVector S.val φ) = 0 := by
    intro S hS
    have : ProductVector S.val φ = ProductVector S.val ψ := by
      funext a
      unfold ProductVector
      refine Fintype.prod_congr _ _ (fun z => ?_)
      rw [hφF z (List.mem_toFinset.mp (hS z.property))]
    rw [this]; exact hA.2.2 S hS
  have hBF : ∀ x ∈ F, x ∉ B := by
    intro x hx hxB
    simp only [B, Finset.mem_filter] at hxB; exact hxB.2.1 hx
  have hφy : ∀ y, y ∉ F → φ y = (g y).2 := fun y hy => by simp [φ, hy]
  obtain ⟨Del, hsat, hcost⟩ := construct Φ F φ hA.1 hloc B hBF t
    (fun y hyF hyB => ((hg y).2 hyF hyB).1)
    (fun y hyF hyB => by
      have hc := ((hg y).2 hyF hyB).2.1.2
      rw [← ext_congr Φ _ {y} φ ψ (hφF' (t y))] at hc
      unfold vecOf; rw [hφy y hyF]; exact hc)
  -- violations are deleted
  have hviol : Violations Φ φ ⊆ Del := by
    intro S hS
    by_contra hSD
    unfold Violations at hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact hS (hsat S hSD)
  have hfar' := hfar φ hunit
  have h1 : ε * (n : ℝ) ^ k ≤ Del.card :=
    hfar'.trans (by exact_mod_cast Finset.card_le_card hviol)
  -- cost in terms of weights
  set Uf := (Finset.univ : Finset (Fin n)).filter (fun y => y ∉ F) with hUf
  set W := (Finset.univ : Finset (Fin n)).filter (fun y => y ∉ F ∧ y ∉ B) with hW
  have hwB : ∀ y ∈ B, w y = 1 := by
    intro y hy
    simp only [B, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    simp only [w]
    have : ∑ i ∈ Finset.Icc 1 J, (if y ∈ R i then Tau i else 0) = ∑ i ∈ Finset.Ioc 0 J, Tau i := by
      apply Finset.sum_congr rfl
      intro i hi; simp [hy.2 i hi]
    rw [this, tau_geo 0 J (Nat.zero_le _)]
    simp [Tau]
  have hcostW : ∑ y ∈ W, ExactDrop Φ (F.take (t y)) φ y (φ y) ≤
      ∑ y ∈ W, w y * (n : ℝ) ^ (k - 1) := by
    apply Finset.sum_le_sum
    intro y hy
    simp only [W, Finset.mem_filter, Finset.mem_univ, true_and] at hy
    rw [drop_congr Φ _ φ ψ y (φ y) (hφF' (t y)), hφy y hy.1]
    exact (((hg y).2 hy.1 hy.2).2.2).le
  have hBsum : (B.card : ℝ) * (n : ℝ) ^ (k - 1) = ∑ y ∈ B, w y * (n : ℝ) ^ (k - 1) := by
    rw [Finset.sum_congr rfl (fun y hy => by rw [hwB y hy]), Finset.sum_const, nsmul_eq_mul]
    try ring
  have hsplit : ∑ y ∈ B, w y + ∑ y ∈ W, w y = ∑ y ∈ Uf, w y := by
    rw [← Finset.sum_filter_add_sum_filter_not Uf (fun y => y ∈ B)]
    congr 1
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext y; simp only [B, Uf, Finset.mem_filter, Finset.mem_univ, true_and] <;> tauto
    · apply Finset.sum_congr _ (fun _ _ => rfl)
      ext y; simp only [W, B, Uf, Finset.mem_filter, Finset.mem_univ, true_and] <;> tauto
  have hUsum : ∑ y ∈ Uf, w y = Tau J * Uf.card + ∑ i ∈ Finset.Icc 1 J, Tau i * (R i).card := by
    simp only [w]
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.sum_comm]
    have : ∀ i ∈ Finset.Icc 1 J, ∑ y ∈ Uf, (if y ∈ R i then Tau i else 0) =
        Tau i * (R i).card := by
      intro i _
      rw [Finset.sum_ite_mem, Finset.sum_const, nsmul_eq_mul]
      have : Uf ∩ R i = R i := by
        apply Finset.inter_eq_right.mpr
        intro y hy
        simp only [Uf, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ((mem_badSet Φ F ψ i y).mp hy).1
      rw [this]; ring
    rw [Finset.sum_congr rfl this]
    ring
  have hUc : (Uf.card : ℝ) ≤ n := by
    have : Uf.card ≤ n := (Finset.card_le_univ Uf).trans (by simp)
    exact_mod_cast this
  have htauJ := tau_scale_le ε hε
  set Ssum := ∑ i ∈ Finset.Icc 1 J, Tau i * ((R i).card : ℝ)
  have h2 : (Del.card : ℝ) ≤ (n : ℝ) ^ (k - 1) * (Tau J * Uf.card + Ssum) := by
    rw [← hUsum, ← hsplit, mul_add, Finset.mul_sum, Finset.mul_sum]
    have := hcost
    rw [hBsum] at this
    have e1 : ∑ y ∈ B, w y * (n : ℝ) ^ (k - 1) = ∑ y ∈ B, (n : ℝ) ^ (k - 1) * w y :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    have e2 : ∑ y ∈ W, w y * (n : ℝ) ^ (k - 1) = ∑ y ∈ W, (n : ℝ) ^ (k - 1) * w y :=
      Finset.sum_congr rfl (fun _ _ => by ring)
    linarith
  have hnk' : (n : ℝ) ^ k = (n : ℝ) ^ (k - 1) * n := by
    rw [← pow_succ]; congr 1; omega
  have hnk1 : (0 : ℝ) < (n : ℝ) ^ (k - 1) := by positivity
  have h3 : ε * n ≤ Tau J * Uf.card + Ssum := by
    have : (n : ℝ) ^ (k - 1) * (ε * n) ≤ (n : ℝ) ^ (k - 1) * (Tau J * Uf.card + Ssum) := by
      calc (n : ℝ) ^ (k - 1) * (ε * n) = ε * (n : ℝ) ^ k := by rw [hnk']; ring
        _ ≤ _ := h1.trans h2
    exact le_of_mul_le_mul_left this hnk1
  have h4 : Tau J * Uf.card ≤ ε / 16 * n :=
    mul_le_mul htauJ hUc (by positivity) (by positivity)
  show 15 * ε * n / 16 ≤ Ssum
  linarith
