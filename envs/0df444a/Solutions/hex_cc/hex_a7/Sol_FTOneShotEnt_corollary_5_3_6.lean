-- Prove2me | solution 1 for FTOneShotEnt.corollary_5_3_6
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:18:54.080751+00:00
-- url     : https://prove2.me/submissions/72a7a4a4-9843-47e3-9cba-d30d254b9d84

import Mathlib
import Definitions.hex_84.hex_2d.Def_FTOneShotEnt_Circuits
import Definitions.hex_e0.hex_76.Def_FTOneShotEnt_Noise
import Definitions.hex_fa.hex_9d.Def_FTOneShotEnt_Moves
import Theorems.hex_ff.hex_7a.Thm_FTOneShotEnt_lemma_5_2_4
import Theorems.hex_f3.hex_14.Thm_FTOneShotEnt_lemma_5_2_5

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

open Matrix FTOneShotEnt

namespace F531

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! operators supported on disjoint sets commute -/

lemma supp_apply {S : Finset V} {A : Op V} (h : IsSupportedOn S A) :
    ∃ B : Matrix (S → Fin 2) (S → Fin 2) ℂ, ∀ i j,
      A i j = if (∀ v, v ∉ S → i v = j v) then B (fun v => i v.1) (fun v => j v.1) else 0 := h

lemma supp_comm (S T : Finset V) (A B : Op V) (hA : IsSupportedOn S A) (hB : IsSupportedOn T B)
    (hST : Disjoint S T) : A * B = B * A := by
  classical
  obtain ⟨BA, hBA⟩ := hA
  obtain ⟨BB, hBB⟩ := hB
  ext i j
  simp only [Matrix.mul_apply, hBA, hBB, ite_mul, zero_mul, mul_ite, mul_zero]
  -- the unique intermediate configurations
  set k1 : V → Fin 2 := fun v => if v ∈ S then j v else i v
  set k2 : V → Fin 2 := fun v => if v ∈ S then i v else j v
  rw [Finset.sum_eq_single k1, Finset.sum_eq_single k2]
  · by_cases hc : ∀ v, v ∉ S → v ∉ T → i v = j v
    · have h1 : ∀ v, v ∉ S → i v = k1 v := by intro v hv; simp [k1, hv]
      have h2 : ∀ v, v ∉ T → k1 v = j v := by
        intro v hv
        by_cases hvS : v ∈ S
        · simp [k1, hvS]
        · simp [k1, hvS]; exact hc v hvS hv
      have h3 : ∀ v, v ∉ T → i v = k2 v := by
        intro v hv
        by_cases hvS : v ∈ S
        · simp [k2, hvS]
        · simp [k2, hvS]; exact hc v hvS hv
      have h4 : ∀ v, v ∉ S → k2 v = j v := by intro v hv; simp [k2, hv]
      rw [if_pos h2, if_pos h1, if_pos h4, if_pos h3]
      have e1 : (fun v : S => k1 v.1) = (fun v : S => j v.1) := by
        funext v; simp [k1, v.2]
      have e2 : (fun v : T => k1 v.1) = (fun v : T => i v.1) := by
        funext v
        have : v.1 ∉ S := fun h => Finset.disjoint_left.mp hST h v.2
        simp [k1, this]
      have e3 : (fun v : T => k2 v.1) = (fun v : T => j v.1) := by
        funext v
        have : v.1 ∉ S := fun h => Finset.disjoint_left.mp hST h v.2
        simp [k2, this]
      have e4 : (fun v : S => k2 v.1) = (fun v : S => i v.1) := by
        funext v; simp [k2, v.2]
      rw [e1, e2, e3, e4, mul_comm]
    · push_neg at hc
      obtain ⟨v, hvS, hvT, hne⟩ := hc
      have n1 : ¬ (∀ w, w ∉ T → k1 w = j w) := by
        intro h
        have h' := h v hvT
        have e : k1 v = i v := by simp [k1, hvS]
        rw [e] at h'
        exact hne h'
      have n2 : ¬ (∀ w, w ∉ T → i w = k2 w) := by
        intro h
        have h' := h v hvT
        have e : k2 v = j v := by simp [k2, hvS]
        rw [e] at h'
        exact hne h'
      rw [if_neg n1, if_neg n2]
      simp
  · intro k _ hk
    split_ifs with h1 h2 <;> try rfl
    exfalso; apply hk
    funext v
    by_cases hvS : v ∈ S
    · simp only [k2, hvS, if_true]
      have : v ∉ T := fun h => Finset.disjoint_left.mp hST hvS h
      exact (h2 v this).symm
    · simp only [k2, hvS, if_false]; exact h1 v hvS
  · intro h; exact absurd (Finset.mem_univ _) h
  · intro k _ hk
    split_ifs with h1 h2 <;> try rfl
    exfalso; apply hk
    funext v
    by_cases hvS : v ∈ S
    · simp only [k1, hvS, if_true]
      have : v ∉ T := fun h => Finset.disjoint_left.mp hST hvS h
      exact h1 v this
    · simp only [k1, hvS, if_false]; exact (h2 v hvS).symm
  · intro h; exact absurd (Finset.mem_univ _) h

lemma isSupp_one (S : Finset V) : IsSupportedOn S (1 : Op V) := by
  refine ⟨1, fun i j => ?_⟩
  simp only [Matrix.one_apply]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h]
    split_ifs with h1 h2
    · exfalso; apply h; funext v
      by_cases hv : v ∈ S
      · exact congrFun h2 ⟨v, hv⟩
      · exact h1 v hv
    · rfl
    · rfl

lemma isSupp_onQubit (q : V) (M : Matrix (Fin 2) (Fin 2) ℂ) : IsSupportedOn {q} (onQubit q M) := by
  refine ⟨fun a b => M (a ⟨q, Finset.mem_singleton_self q⟩) (b ⟨q, Finset.mem_singleton_self q⟩),
    fun i j => ?_⟩
  simp only [onQubit, tensorOp, Matrix.of_apply]
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ q)]
  simp only [Function.update_self]
  split_ifs with h
  · rw [Finset.prod_eq_one, mul_one]
    intro v hv
    have hvq : v ≠ q := Finset.ne_of_mem_erase hv
    rw [Function.update_of_ne hvq, h v (by simpa using hvq)]
    simp
  · push_neg at h
    obtain ⟨v, hv, hne⟩ := h
    have hvq : v ≠ q := by simpa using hv
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hvq, Finset.mem_univ v⟩), mul_zero]
    rw [Function.update_of_ne hvq]
    simp [Matrix.one_apply, hne]

lemma onPair_apply (q1 q2 : V) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i k : V → Fin 2) :
    onPair q1 q2 U i k =
      if (∀ v, v ≠ q1 → v ≠ q2 → i v = k v) then U (i q1, i q2) (k q1, k q2) else 0 := by
  simp only [onPair, Matrix.of_apply]
  split_ifs with h
  · rw [Finset.prod_eq_one, mul_one]
    intro v _
    split_ifs with h1 h2
    · rfl
    · rfl
    · push_neg at h1; exact absurd (h v h1.1 h1.2) h2
  · push_neg at h
    obtain ⟨v, h1, h2, h3⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ v), mul_zero]
    simp [h1, h2, h3]

lemma isSupp_onPair (q1 q2 : V) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    IsSupportedOn {q1, q2} (onPair q1 q2 U) := by
  refine ⟨fun a b => U (a ⟨q1, by simp⟩, a ⟨q2, by simp⟩) (b ⟨q1, by simp⟩, b ⟨q2, by simp⟩),
    fun i j => ?_⟩
  rw [onPair_apply]
  congr 1
  apply propext
  constructor
  · intro h v hv
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv
    exact h v hv.1 hv.2
  · intro h v h1 h2
    exact h v (by simp [h1, h2])

lemma kraus_supp (C : Circuit V) (t : ℕ) (g : Gate V) (hg : C.gateWF t g) (x : Record)
    (y : V → Fin 2) : IsSupportedOn g.support (Gate.kraus x y g) := by
  cases g with
  | idle q => exact isSupp_one _
  | prep q => exact isSupp_onQubit q _
  | meas q l => exact isSupp_onQubit q _
  | u1 q U => exact isSupp_onQubit q _
  | u2 q1 q2 U => exact isSupp_onPair q1 q2 U
  | ctrl S U => exact (hg.1 x).2

lemma up_supp (C : Circuit V) (t : ℕ) (g : Gate V) (hg : C.gateWF t g) (x : Record) :
    IsSupportedOn g.support (Gate.unitaryPart x g) := by
  cases g with
  | idle q => exact isSupp_one _
  | prep q => exact isSupp_one _
  | meas q l => exact isSupp_one _
  | u1 q U => exact isSupp_onQubit q _
  | u2 q1 q2 U => exact isSupp_onPair q1 q2 U
  | ctrl S U => exact (hg.1 x).2

lemma pw_disj (L : List (Gate V)) (hL : L.Pairwise (fun g h => Disjoint g.support h.support)) :
    ∀ g ∈ L, ∀ h ∈ L, g ≠ h → Disjoint g.support h.support := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.pairwise_cons] at hL
    intro g hg h hh hgh
    rcases List.mem_cons.mp hg with rfl | hg'
    · rcases List.mem_cons.mp hh with rfl | hh'
      · exact absurd rfl hgh
      · exact hL.1 h hh'
    · rcases List.mem_cons.mp hh with rfl | hh'
      · exact (hL.1 g hg').symm
      · exact ih hL.2 g hg' h hh' hgh

lemma layer_comm (L : List (Gate V)) (hL : L.Pairwise (fun g h => Disjoint g.support h.support))
    (f : Gate V → Op V) (hf : ∀ g ∈ L, IsSupportedOn g.support (f g)) :
    ∀ g ∈ L, ∀ h ∈ L, Commute (f g) (f h) := by
  intro g hg h hh
  by_cases hgh : g = h
  · subst hgh; exact Commute.refl _
  · have hd : Disjoint g.support h.support :=
      pw_disj L hL g hg h hh hgh
    exact supp_comm _ _ _ _ (hf g hg) (hf h hh) hd

/-! reordering products of commuting families -/

lemma prod_split (L : List (Gate V)) (f : Gate V → Op V) (hc : ∀ g ∈ L, ∀ h ∈ L, Commute (f g) (f h))
    (p : Gate V → Prop) [DecidablePred p] :
    (L.map f).prod = (L.map (fun g => if p g then f g else 1)).prod *
      (L.map (fun g => if p g then 1 else f g)).prod := by
  induction L with
  | nil => simp
  | cons g L ih =>
    have hc' : ∀ g ∈ L, ∀ h ∈ L, Commute (f g) (f h) :=
      fun a ha b hb => hc a (List.mem_cons_of_mem _ ha) b (List.mem_cons_of_mem _ hb)
    simp only [List.map_cons, List.prod_cons]
    rw [ih hc']
    have hcomm : Commute (f g) (L.map (fun g => if p g then f g else 1)).prod := by
      apply Commute.list_prod_right
      intro b hb
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hb
      split_ifs
      · exact hc g List.mem_cons_self a (List.mem_cons_of_mem _ ha)
      · exact Commute.one_right _
    split_ifs with hp
    · simp only [Matrix.one_mul, Matrix.mul_assoc]
    · rw [Matrix.one_mul, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hcomm.eq]

lemma prod_colours {k : ℕ} (L : List (Gate V)) (col : Gate V → Fin k) :
    ∀ (cs : List (Fin k)) (f : Gate V → Op V), cs.Nodup →
      (∀ g ∈ L, ∀ h ∈ L, Commute (f g) (f h)) → (∀ g ∈ L, col g ∉ cs → f g = 1) →
      (L.map f).prod = (cs.map (fun α => (L.map (fun g => if col g = α then f g else 1)).prod)).prod := by
  intro cs
  induction cs with
  | nil =>
    intro f _ _ hf
    simp only [List.map_nil, List.prod_nil]
    apply List.prod_eq_one
    intro x hx
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hx
    exact hf g hg (List.not_mem_nil)
  | cons α cs ih =>
    intro f hnd hc hf
    rw [List.nodup_cons] at hnd
    rw [prod_split L f hc (fun g => col g = α)]
    simp only [List.map_cons, List.prod_cons]
    congr 1
    have hc' : ∀ g ∈ L, ∀ h ∈ L, Commute (if col g = α then 1 else f g) (if col h = α then 1 else f h) := by
      intro g hg h hh
      split_ifs
      · exact Commute.refl _
      · exact Commute.one_left _
      · exact Commute.one_right _
      · exact hc g hg h hh
    rw [ih (fun g => if col g = α then 1 else f g) hnd.2 hc' (by
      intro g hg hcs
      split_ifs with h
      · rfl
      · exact hf g hg (by simp [h, hcs]))]
    congr 1
    apply List.map_congr_left
    intro β hβ
    have hβα : β ≠ α := fun h => hnd.1 (h ▸ hβ)
    congr 1
    apply List.map_congr_left
    intro g _
    by_cases h1 : col g = β
    · rw [if_pos h1, if_pos h1, if_neg (by rw [h1]; exact hβα)]
    · rw [if_neg h1, if_neg h1]

/-! splitting a layer -/

def pmiB : Gate V → Bool
  | Gate.idle _ => true
  | Gate.prep _ => true
  | Gate.meas _ _ => true
  | _ => false

lemma pmiB_iff (g : Gate V) : pmiB g = true ↔ g.IsPrepMeasIdle := by
  cases g <;> simp [pmiB, Gate.IsPrepMeasIdle]

lemma not_pmi_unitary (g : Gate V) (h : pmiB g = false) : g.IsUnitaryGate := by
  cases g <;> simp_all [pmiB, Gate.IsUnitaryGate]

noncomputable def idles (g : Gate V) : List (Gate V) := g.support.toList.map Gate.idle

noncomputable def pPart (L : List (Gate V)) : List (Gate V) :=
  L.flatMap (fun g => if pmiB g then [g] else idles g)

noncomputable def uPart (L : List (Gate V)) : List (Gate V) :=
  L.flatMap (fun g => if pmiB g then idles g else [g])

noncomputable def colPart {k : ℕ} (col : Gate V → Fin k) (L : List (Gate V)) (α : Fin k) :
    List (Gate V) :=
  L.flatMap (fun g => if pmiB g then idles g else if col g = α then [g] else idles g)

lemma prod_flatMap (L : List (Gate V)) (h : Gate V → List (Gate V)) (f : Gate V → Op V) :
    ((L.flatMap h).map f).prod = (L.map (fun g => ((h g).map f).prod)).prod := by
  induction L with
  | nil => simp
  | cons g L ih => simp [List.flatMap_cons, List.map_append, List.prod_append, ih]

lemma idles_kraus (g : Gate V) (x : Record) (y : V → Fin 2) :
    ((idles g).map (Gate.kraus x y)).prod = 1 := by
  unfold idles
  rw [List.map_map]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
  rfl

lemma idles_up (g : Gate V) (x : Record) :
    ((idles g).map (Gate.unitaryPart x)).prod = 1 := by
  unfold idles
  rw [List.map_map]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
  rfl

lemma single_prod (g : Gate V) (f : Gate V → Op V) : (([g] : List (Gate V)).map f).prod = f g := by
  simp

lemma pPart_kraus (L : List (Gate V)) (x : Record) (y : V → Fin 2) :
    layerKraus (pPart L) x y = (L.map (fun g => if pmiB g then Gate.kraus x y g else 1)).prod := by
  unfold layerKraus pPart
  rw [prod_flatMap]
  congr 1
  apply List.map_congr_left
  intro g _
  split_ifs
  · exact single_prod g _
  · exact idles_kraus g x y

lemma colPart_kraus {k : ℕ} (col : Gate V → Fin k) (L : List (Gate V)) (α : Fin k) (x : Record)
    (y : V → Fin 2) :
    layerKraus (colPart col L α) x y =
      (L.map (fun g => if pmiB g then 1 else if col g = α then Gate.kraus x y g else 1)).prod := by
  unfold layerKraus colPart
  rw [prod_flatMap]
  congr 1
  apply List.map_congr_left
  intro g _
  split_ifs
  · exact idles_kraus g x y
  · exact single_prod g _
  · exact idles_kraus g x y

lemma uPart_up (L : List (Gate V)) (x : Record) :
    ((uPart L).map (Gate.unitaryPart x)).prod =
      (L.map (fun g => if pmiB g then 1 else Gate.unitaryPart x g)).prod := by
  unfold uPart
  rw [prod_flatMap]
  congr 1
  apply List.map_congr_left
  intro g _
  split_ifs
  · exact idles_up g x
  · exact single_prod g _

lemma colPart_up {k : ℕ} (col : Gate V → Fin k) (L : List (Gate V)) (α : Fin k) (x : Record) :
    ((colPart col L α).map (Gate.unitaryPart x)).prod =
      (L.map (fun g => if pmiB g then 1 else if col g = α then Gate.unitaryPart x g else 1)).prod := by
  unfold colPart
  rw [prod_flatMap]
  congr 1
  apply List.map_congr_left
  intro g _
  split_ifs
  · exact idles_up g x
  · exact single_prod g _
  · exact idles_up g x

lemma pPart_up (L : List (Gate V)) (x : Record) : ((pPart L).map (Gate.unitaryPart x)).prod = 1 := by
  unfold pPart
  rw [prod_flatMap]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
  split_ifs with h
  · rw [single_prod]
    cases g <;> simp_all [pmiB, Gate.unitaryPart]
  · exact idles_up g x

lemma kraus_y_free (g : Gate V) (h : pmiB g = false) (x : Record) (y y' : V → Fin 2) :
    Gate.kraus x y g = Gate.kraus x y' g := by
  cases g <;> simp_all [pmiB, Gate.kraus]

/-- the per-layer decomposition of a product of commuting gate operators -/
lemma layer_decomp {k : ℕ} (col : Gate V → Fin k) (L : List (Gate V)) (f : Gate V → Op V)
    (hc : ∀ g ∈ L, ∀ h ∈ L, Commute (f g) (f h)) :
    (L.map f).prod =
      ((List.finRange k).reverse.map (fun α =>
        (L.map (fun g => if pmiB g then 1 else if col g = α then f g else 1)).prod)).prod *
      (L.map (fun g => if pmiB g then f g else 1)).prod := by
  rw [prod_split L f hc (fun g => pmiB g = false)]
  congr 1
  · have hc' : ∀ g ∈ L, ∀ h ∈ L,
        Commute (if pmiB g = false then f g else 1) (if pmiB h = false then f h else 1) := by
      intro g hg h hh
      split_ifs
      · exact hc g hg h hh
      · exact Commute.one_right _
      · exact Commute.one_left _
      · exact Commute.refl _
    rw [prod_colours L col (List.finRange k).reverse (fun g => if pmiB g = false then f g else 1)
      (List.nodup_reverse.mpr (List.nodup_finRange k)) hc'
      (fun g _ hn => absurd (by simp) hn)]
    congr 1
    apply List.map_congr_left
    intro α _
    congr 1
    apply List.map_congr_left
    intro g _
    cases hb : pmiB g <;> simp
  · congr 1
    apply List.map_congr_left
    intro g _
    cases hb : pmiB g <;> simp

/-! circuits built from uniform blocks -/

noncomputable def mkC (D : ℕ) (f : ℕ → List (List (Gate V))) : Circuit V := ⟨(List.range D).flatMap f⟩

lemma mkC_length (D m : ℕ) (f : ℕ → List (List (Gate V))) (hf : ∀ t, (f t).length = m) :
    ((List.range D).flatMap f).length = m * D := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [hf]; ring

lemma mkC_depth (D m : ℕ) (f : ℕ → List (List (Gate V))) (hf : ∀ t, (f t).length = m) :
    (mkC D f).depth = m * D := mkC_length D m f hf

lemma mkC_layerAt (D m : ℕ) (f : ℕ → List (List (Gate V))) (hf : ∀ t, (f t).length = m)
    (t i : ℕ) (ht : t < D) (hi : i < m) : (mkC D f).layerAt (m * t + i) = (f t).getD i [] := by
  simp only [mkC, Circuit.layerAt]
  induction D with
  | zero => omega
  | succ D ih =>
    rw [List.range_succ, List.flatMap_append]
    rcases Nat.lt_succ_iff_lt_or_eq.mp ht with h | h
    · rw [List.getD_append _ _ _ _ (by rw [mkC_length D m f hf]; nlinarith)]
      exact ih h
    · subst h
      rw [List.getD_append_right _ _ _ _ (by rw [mkC_length t m f hf]; nlinarith),
        mkC_length t m f hf]
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
      congr 1
      ring_nf; omega

lemma mkC_layerAt_ge (D m : ℕ) (f : ℕ → List (List (Gate V))) (hf : ∀ t, (f t).length = m)
    (s : ℕ) (hs : m * D ≤ s) : (mkC D f).layerAt s = [] := by
  simp only [mkC, Circuit.layerAt]
  rw [List.getD_eq_default _ _ (by rw [mkC_length D m f hf]; exact hs)]

/-- every layer index of a block circuit -/
lemma mkC_layerAt' (D m : ℕ) (hm : 0 < m) (f : ℕ → List (List (Gate V))) (hf : ∀ t, (f t).length = m)
    (s : ℕ) : (mkC D f).layerAt s = if s / m < D then (f (s / m)).getD (s % m) [] else [] := by
  split_ifs with h
  · have := mkC_layerAt D m f hf (s / m) (s % m) h (Nat.mod_lt s hm)
    rwa [Nat.div_add_mod] at this
  · apply mkC_layerAt_ge D m f hf
    by_contra hc
    push_neg at hc
    exact h ((Nat.div_lt_iff_lt_mul hm).mpr (by rw [mul_comm]; exact hc))

lemma measLabel_some (g : Gate V) (l : ℕ) : g.measLabel? = some l ↔ ∃ q, g = Gate.meas q l := by
  cases g <;> simp [Gate.measLabel?]

lemma mem_flatten_getD (layers : List (List (Gate V))) (g : Gate V) :
    g ∈ layers.flatten ↔ ∃ t, g ∈ layers.getD t [] := by
  rw [List.mem_flatten]
  constructor
  · rintro ⟨L, hL, hg⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp hL
    exact ⟨t, by rw [List.getD_eq_getElem _ _ ht]; exact hg⟩
  · rintro ⟨t, ht⟩
    by_cases h : t < layers.length
    · rw [List.getD_eq_getElem _ _ h] at ht
      exact ⟨_, List.getElem_mem h, ht⟩
    · rw [List.getD_eq_default _ _ (by omega)] at ht
      simp at ht

lemma mem_take_flatten_getD (layers : List (List (Gate V))) (g : Gate V) (t : ℕ) :
    g ∈ (layers.take t).flatten ↔ ∃ s, s < t ∧ g ∈ layers.getD s [] := by
  rw [mem_flatten_getD]
  constructor
  · rintro ⟨s, hs⟩
    by_cases h : s < (layers.take t).length
    · rw [List.getD_eq_getElem _ _ h, List.getElem_take] at hs
      simp only [List.length_take] at h
      refine ⟨s, by omega, ?_⟩
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hs
    · rw [List.getD_eq_default _ _ (by omega)] at hs
      simp at hs
  · rintro ⟨s, hst, hs⟩
    refine ⟨s, ?_⟩
    by_cases h : s < layers.length
    · rw [List.getD_eq_getElem _ _ h] at hs
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_take]
      exact hs
    · rw [List.getD_eq_default _ _ (by omega)] at hs
      simp at hs

lemma mem_measLabels (C : Circuit V) (l : ℕ) :
    l ∈ C.measLabels ↔ ∃ t q, Gate.meas q l ∈ C.layerAt t := by
  simp only [Circuit.measLabels, Circuit.measLabelList, List.mem_toFinset, List.mem_filterMap,
    measLabel_some]
  constructor
  · rintro ⟨g, hg, q, rfl⟩
    obtain ⟨t, ht⟩ := (mem_flatten_getD _ _).mp hg
    exact ⟨t, q, ht⟩
  · rintro ⟨t, q, h⟩
    exact ⟨_, (mem_flatten_getD _ _).mpr ⟨t, h⟩, q, rfl⟩

lemma mem_labelsBefore (C : Circuit V) (t l : ℕ) :
    l ∈ C.labelsBefore t ↔ ∃ s q, s < t ∧ Gate.meas q l ∈ C.layerAt s := by
  simp only [Circuit.labelsBefore, List.mem_toFinset, List.mem_filterMap, measLabel_some]
  constructor
  · rintro ⟨g, hg, q, rfl⟩
    obtain ⟨s, hs, h⟩ := (mem_take_flatten_getD _ _ _).mp hg
    exact ⟨s, q, hs, h⟩
  · rintro ⟨s, q, hs, h⟩
    exact ⟨_, (mem_take_flatten_getD _ _ _).mpr ⟨s, hs, h⟩, q, rfl⟩


lemma layers_eq' (C : Circuit V) : C.layers = (List.range C.depth).map C.layerAt := by
  apply List.ext_getElem
  · simp [Circuit.depth]
  · intro i h1 h2
    simp only [List.getElem_map, List.getElem_range, Circuit.layerAt]
    rw [List.getD_eq_getElem _ _ h1]

/-! pieces of a split layer -/

noncomputable def piece (b : Gate V → Bool) (h : Gate V) : List (Gate V) := if b h then [h] else idles h

lemma pPart_eq (L : List (Gate V)) : pPart L = L.flatMap (piece pmiB) := by
  unfold pPart piece; rfl

lemma uPart_eq (L : List (Gate V)) : uPart L = L.flatMap (piece (fun h => !pmiB h)) := by
  unfold uPart piece
  congr 1; funext h
  cases hb : pmiB h <;> simp [hb]

lemma colPart_eq {k : ℕ} (col : Gate V → Fin k) (L : List (Gate V)) (α : Fin k) :
    colPart col L α = L.flatMap (piece (fun h => !pmiB h && decide (col h = α))) := by
  unfold colPart piece
  congr 1; funext h
  cases hb : pmiB h <;> by_cases hc : col h = α <;> simp [hb, hc]

lemma mem_idles (g h : Gate V) : g ∈ idles h ↔ ∃ q ∈ h.support, g = Gate.idle q := by
  unfold idles
  simp only [List.mem_map, Finset.mem_toList]
  constructor
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩
  · rintro ⟨q, hq, rfl⟩; exact ⟨q, hq, rfl⟩

lemma piece_sub (b : Gate V → Bool) (h g : Gate V) (hg : g ∈ piece b h) : g.support ⊆ h.support := by
  unfold piece at hg
  split_ifs at hg
  · rw [List.mem_singleton] at hg; subst hg; exact le_rfl
  · obtain ⟨q, hq, rfl⟩ := (mem_idles g h).mp hg
    intro x hx
    simp only [Gate.support, Finset.mem_singleton] at hx
    rw [hx]; exact hq

lemma piece_pw (b : Gate V → Bool) (h : Gate V) :
    (piece b h).Pairwise (fun g g' => Disjoint g.support g'.support) := by
  unfold piece
  split_ifs
  · exact List.pairwise_singleton _ _
  · unfold idles
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ h.support.nodup_toList
    intro a c hac
    simp [Gate.support, hac]

lemma piece_cover (b : Gate V → Bool) (h : Gate V) (v : V) (hv : v ∈ h.support) :
    ∃ g ∈ piece b h, v ∈ g.support := by
  unfold piece
  split_ifs
  · exact ⟨h, List.mem_singleton_self h, hv⟩
  · exact ⟨Gate.idle v, (mem_idles _ _).mpr ⟨v, hv, rfl⟩, by simp [Gate.support]⟩

lemma piece_partition (b : Gate V → Bool) (L : List (Gate V)) (hL : Circuit.IsPartitionLayer L) :
    Circuit.IsPartitionLayer (L.flatMap (piece b)) := by
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_flatMap]
    refine ⟨fun h _ => piece_pw b h, ?_⟩
    refine List.Pairwise.imp ?_ hL.1
    intro a c hac x hx y hy
    exact Finset.disjoint_of_subset_left (piece_sub b a x hx)
      (Finset.disjoint_of_subset_right (piece_sub b c y hy) hac)
  · intro v
    obtain ⟨h, hh, hv⟩ := hL.2 v
    obtain ⟨g, hg, hvg⟩ := piece_cover b h v hv
    exact ⟨g, List.mem_flatMap.mpr ⟨h, hh, hg⟩, hvg⟩

lemma idleLayer_partition : Circuit.IsPartitionLayer (idleLayer V) := by
  refine ⟨?_, ?_⟩
  · unfold idleLayer
    rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ (Finset.univ : Finset V).nodup_toList
    intro a c hac
    simp [Gate.support, hac]
  · intro v
    exact ⟨Gate.idle v, by simp [idleLayer], by simp [Gate.support]⟩

lemma mem_idleLayer (g : Gate V) : g ∈ idleLayer V ↔ ∃ q, g = Gate.idle q := by
  unfold idleLayer
  simp only [List.mem_map, Finset.mem_toList, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨q, rfl⟩; exact ⟨q, rfl⟩
  · rintro ⟨q, rfl⟩; exact ⟨q, rfl⟩

lemma mem_piece (b : Gate V → Bool) (h g : Gate V) :
    g ∈ piece b h ↔ (b h = true ∧ g = h) ∨ (b h = false ∧ ∃ q ∈ h.support, g = Gate.idle q) := by
  unfold piece
  cases hb : b h
  · simp [mem_idles]
  · simp

lemma gateWF_transfer (C C' : Circuit V) (t s : ℕ) (g : Gate V) (hg : C.gateWF t g)
    (hl : ∀ l ∈ C.labelsBefore t, l ∈ C'.labelsBefore s) : C'.gateWF s g := by
  cases g with
  | ctrl S U =>
    refine ⟨hg.1, fun x y hxy => hg.2 x y (fun l hl' => hxy l (hl l hl'))⟩
  | _ => exact hg

lemma piece_filterMap (b : Gate V → Bool) (L : List (Gate V)) :
    (L.flatMap (piece b)).filterMap Gate.measLabel? =
      L.filterMap (fun h => if b h then h.measLabel? else none) := by
  induction L with
  | nil => rfl
  | cons h L ih =>
    rw [List.flatMap_cons, List.filterMap_append, ih]
    unfold piece
    cases hb : b h
    · simp only [Bool.false_eq_true, if_false]
      have : List.filterMap Gate.measLabel? (idles h) = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro a ha
        obtain ⟨q, _, rfl⟩ := (mem_idles a h).mp ha
        rfl
      rw [this, List.nil_append]
      simp [List.filterMap_cons, hb]
    · simp only [if_true, List.filterMap_cons, hb]
      cases h.measLabel? <;> rfl

/-! edge colouring and gate colours -/

lemma exists_colouring (G : SimpleGraph V) :
    ∃ c : G.edgeSet → Fin (max (edgeChromaticNumber G) 1), IsEdgeColoring G c := by
  classical
  obtain ⟨cc⟩ := SimpleGraph.colorable_chromaticNumber_of_fintype G.lineGraph
  refine ⟨fun e => Fin.castLE (le_max_left _ _) (cc e), ?_⟩
  intro e f hef hv
  intro heq
  have hadj : G.lineGraph.Adj e f := by
    obtain ⟨v, hve, hvf⟩ := hv
    refine ⟨hef, v, ?_, ?_⟩ <;> assumption
  exact cc.valid hadj (Fin.castLE_injective _ heq)

open Classical in
noncomputable def col (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) (c : G.edgeSet → Fin k) :
    Gate V → Fin k
  | Gate.u2 q1 q2 _ => if h : G.Adj q1 q2 then c ⟨s(q1, q2), (SimpleGraph.mem_edgeSet G).mpr h⟩
      else ⟨0, hk⟩
  | Gate.ctrl S _ => if h : ∃ a b, S = {a, b} ∧ G.Adj a b then
      c ⟨s(h.choose, h.choose_spec.choose),
        (SimpleGraph.mem_edgeSet G).mpr h.choose_spec.choose_spec.2⟩ else ⟨0, hk⟩
  | _ => ⟨0, hk⟩

lemma colourClass_adj (G : SimpleGraph V) {k : ℕ} (c : G.edgeSet → Fin k) (α : Fin k) (a b : V)
    (hab : G.Adj a b) (hc : c ⟨s(a, b), (SimpleGraph.mem_edgeSet G).mpr hab⟩ = α) :
    (colourClass G c α).Adj a b := by
  unfold colourClass
  rw [SimpleGraph.fromEdgeSet_adj]
  exact ⟨⟨(SimpleGraph.mem_edgeSet G).mpr hab, hc⟩, G.ne_of_adj hab⟩

lemma col_local (G : SimpleGraph V) {k : ℕ} (hk : 0 < k) (c : G.edgeSet → Fin k) (g : Gate V)
    (hloc : g.IsLocalGate G id) : g.IsLocalGate (colourClass G c (col G hk c g)) id := by
  classical
  cases g with
  | u2 q1 q2 U =>
    have hadj : G.Adj q1 q2 := hloc
    show (colourClass G c (col G hk c (Gate.u2 q1 q2 U))).Adj q1 q2
    apply colourClass_adj G c _ q1 q2 hadj
    simp only [col, dif_pos hadj]
  | ctrl S U =>
    rcases hloc with ⟨hcard, hadj⟩ | ht
    · left
      refine ⟨hcard, ?_⟩
      intro a ha b hb hab
      have hS : S = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          simp only [Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> assumption
        · rw [Finset.card_pair hab]; exact hcard
      have hex : ∃ a b, S = {a, b} ∧ G.Adj a b := ⟨a, b, hS, hadj a ha b hb hab⟩
      have hspec := hex.choose_spec.choose_spec
      set a' := hex.choose
      set b' := hex.choose_spec.choose
      have hcol : col G hk c (Gate.ctrl S U) =
          c ⟨s(a', b'), (SimpleGraph.mem_edgeSet G).mpr hspec.2⟩ := by
        simp only [col, dif_pos hex]
        rfl
      rw [hcol]
      have hsym : s(a, b) = s(a', b') := by
        have h1 : ({a, b} : Finset V) = {a', b'} := by rw [← hS, hspec.1]
        have ha' : a ∈ ({a', b'} : Finset V) := by rw [← h1]; simp
        have hb' : b ∈ ({a', b'} : Finset V) := by rw [← h1]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact absurd rfl hab
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hab
      have hadj' : G.Adj a b := hadj a ha b hb hab
      apply colourClass_adj G c _ a b hadj'
      congr 1
      exact Subtype.ext hsym
    · right; exact ht
  | _ => trivial

/-! well-formedness of block circuits -/

lemma measLabel_none_of_not_pmi (h : Gate V) (hb : pmiB h = false) : h.measLabel? = none := by
  cases h <;> simp_all [pmiB, Gate.measLabel?]

lemma lab_pPart (L : List (Gate V)) : (pPart L).filterMap Gate.measLabel? = L.filterMap Gate.measLabel? := by
  rw [pPart_eq, piece_filterMap]
  congr 1
  funext h
  cases hb : pmiB h
  · simp [measLabel_none_of_not_pmi h hb]
  · simp

lemma lab_uPart (L : List (Gate V)) : (uPart L).filterMap Gate.measLabel? = [] := by
  rw [uPart_eq, piece_filterMap, List.filterMap_eq_nil_iff]
  intro h _
  cases hb : pmiB h
  · simp [measLabel_none_of_not_pmi h hb]
  · simp [hb]

lemma lab_colPart {k : ℕ} (col : Gate V → Fin k) (L : List (Gate V)) (α : Fin k) :
    (colPart col L α).filterMap Gate.measLabel? = [] := by
  rw [colPart_eq, piece_filterMap, List.filterMap_eq_nil_iff]
  intro h _
  cases hb : pmiB h
  · simp [measLabel_none_of_not_pmi h hb]
  · simp [hb]

lemma lab_idle : (idleLayer V).filterMap Gate.measLabel? = [] := by
  rw [List.filterMap_eq_nil_iff]
  intro g hg
  obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
  rfl

lemma flatten_flatMap' {α : Type*} (l : List ℕ) (f : ℕ → List (List α)) :
    (l.flatMap f).flatten = l.flatMap (fun t => (f t).flatten) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.flatten_append, ih]

lemma filterMap_flatMap' {α β : Type*} (l : List ℕ) (F : ℕ → List α) (g : α → Option β) :
    (l.flatMap F).filterMap g = l.flatMap (fun t => (F t).filterMap g) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, List.filterMap_append, ih]

def Derived (C : Circuit V) (t : ℕ) (L' : List (Gate V)) : Prop :=
  L' = C.layerAt t ∨ L' = idleLayer V ∨ ∃ b : Gate V → Bool, L' = (C.layerAt t).flatMap (piece b)

lemma mkC_measLabelList (C : Circuit V) (f : ℕ → List (List (Gate V)))
    (hlab : ∀ t < C.depth, ((f t).flatten).filterMap Gate.measLabel? =
      (C.layerAt t).filterMap Gate.measLabel?) :
    (mkC C.depth f).measLabelList = C.measLabelList := by
  simp only [Circuit.measLabelList, mkC]
  rw [flatten_flatMap', filterMap_flatMap']
  conv_rhs => rw [layers_eq' C]
  rw [← List.flatMap_def, filterMap_flatMap']
  apply List.flatMap_congr
  intro t ht
  exact hlab t (List.mem_range.mp ht)

theorem mkC_wf (C : Circuit V) (hC : C.WellFormed) (m : ℕ) (hm : 0 < m)
    (f : ℕ → List (List (Gate V))) (hf : ∀ t, (f t).length = m)
    (hder : ∀ t < C.depth, ∀ L' ∈ f t, Derived C t L')
    (hfirst : ∀ t < C.depth, ∀ q l, Gate.meas q l ∈ C.layerAt t → Gate.meas q l ∈ (f t).getD 0 [])
    (hlab : ∀ t < C.depth, ((f t).flatten).filterMap Gate.measLabel? =
      (C.layerAt t).filterMap Gate.measLabel?) :
    (mkC C.depth f).WellFormed := by
  refine ⟨?_, ?_⟩
  · intro s hs
    rw [mkC_depth C.depth m f hf] at hs
    have ht : s / m < C.depth := by
      rw [Nat.div_lt_iff_lt_mul hm]; rw [mul_comm]; exact hs
    have hi : s % m < m := Nat.mod_lt s hm
    rw [mkC_layerAt' C.depth m hm f hf s, if_pos ht]
    have hmem : (f (s / m)).getD (s % m) [] ∈ f (s / m) := by
      rw [List.getD_eq_getElem _ _ (by rw [hf]; exact hi)]
      exact List.getElem_mem _
    have hCt := hC.1 (s / m) ht
    have hlabels : ∀ l ∈ C.labelsBefore (s / m), l ∈ (mkC C.depth f).labelsBefore s := by
      intro l hl
      obtain ⟨s', q, hs', hq⟩ := (mem_labelsBefore C (s / m) l).mp hl
      rw [mem_labelsBefore]
      refine ⟨m * s', q, ?_, ?_⟩
      · have h1 : m * (s' + 1) ≤ m * (s / m) := Nat.mul_le_mul_left m hs'
        have h2 : m * (s / m) ≤ s := Nat.mul_div_le s m
        nlinarith
      · have := mkC_layerAt C.depth m f hf s' 0 (by omega) hm
        rw [Nat.add_zero] at this
        rw [this]
        exact hfirst s' (by omega) q l hq
    rcases hder (s / m) ht _ hmem with h | h | ⟨b, h⟩
    · rw [h]
      exact ⟨hCt.1, fun g hg => gateWF_transfer C _ (s / m) s g (hCt.2 g hg) hlabels⟩
    · rw [h]
      refine ⟨idleLayer_partition, fun g hg => ?_⟩
      obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
      trivial
    · rw [h]
      refine ⟨piece_partition b _ hCt.1, fun g hg => ?_⟩
      obtain ⟨g0, hg0, hgp⟩ := List.mem_flatMap.mp hg
      rcases (mem_piece b g0 g).mp hgp with ⟨_, rfl⟩ | ⟨_, q, _, rfl⟩
      · exact gateWF_transfer C _ (s / m) s g (hCt.2 g hg0) hlabels
      · trivial
  · rw [mkC_measLabelList C f hlab]; exact hC.2

/-! the five circuits -/

section Spec
variable (C : Circuit V) (k : ℕ) (col : Gate V → Fin k)

noncomputable def b1 (t : ℕ) : List (List (Gate V)) := [C.layerAt t, idleLayer V]
noncomputable def b2 (t : ℕ) : List (List (Gate V)) :=
  if t % 2 = 0 then [pPart (C.layerAt t), uPart (C.layerAt t)] else [C.layerAt t, idleLayer V]
noncomputable def b3 (t : ℕ) : List (List (Gate V)) := [pPart (C.layerAt t), uPart (C.layerAt t)]
noncomputable def b4 (t : ℕ) : List (List (Gate V)) :=
  [pPart (C.layerAt t), uPart (C.layerAt t)] ++ List.replicate (k - 1) (idleLayer V)
noncomputable def b5 (t : ℕ) : List (List (Gate V)) :=
  pPart (C.layerAt t) :: (List.finRange k).map (colPart col (C.layerAt t))

lemma b1_len (t : ℕ) : (b1 C t).length = 2 := rfl
lemma b2_len (t : ℕ) : (b2 C t).length = 2 := by unfold b2; split_ifs <;> rfl
lemma b3_len (t : ℕ) : (b3 C t).length = 2 := rfl
lemma b4_len (hk : 1 ≤ k) (t : ℕ) : (b4 C k t).length = k + 1 := by
  simp [b4]; omega
lemma b5_len (t : ℕ) : (b5 C k col t).length = k + 1 := by simp [b5]

lemma meas_mem_pPart (L : List (Gate V)) (q : V) (l : ℕ) (h : Gate.meas q l ∈ L) :
    Gate.meas q l ∈ pPart L := by
  rw [pPart_eq]
  exact List.mem_flatMap.mpr ⟨_, h, (mem_piece _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩

lemma der_pPart (t : ℕ) : Derived C t (pPart (C.layerAt t)) := Or.inr (Or.inr ⟨_, pPart_eq _⟩)
lemma der_uPart (t : ℕ) : Derived C t (uPart (C.layerAt t)) := Or.inr (Or.inr ⟨_, uPart_eq _⟩)
lemma der_colPart (t : ℕ) (α : Fin k) : Derived C t (colPart col (C.layerAt t) α) :=
  Or.inr (Or.inr ⟨_, colPart_eq _ _ _⟩)

variable (hC : C.WellFormed)
include hC

lemma wf1 : (mkC C.depth (b1 C)).WellFormed := by
  apply mkC_wf C hC 2 (by norm_num) _ (b1_len C)
  · intro t _ L' hL'
    simp only [b1, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL'
    rcases hL' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  · intro t _ q l h; simpa [b1] using h
  · intro t _; simp [b1, List.filterMap_append, lab_idle]

lemma wf2 : (mkC C.depth (b2 C)).WellFormed := by
  apply mkC_wf C hC 2 (by norm_num) _ (b2_len C)
  · intro t _ L' hL'
    unfold b2 at hL'
    split_ifs at hL'
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL'
      rcases hL' with rfl | rfl
      · exact der_pPart C t
      · exact der_uPart C t
    · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL'
      rcases hL' with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
  · intro t _ q l h
    unfold b2
    split_ifs
    · exact meas_mem_pPart _ q l h
    · simpa using h
  · intro t _
    unfold b2
    split_ifs
    · simp [List.filterMap_append, lab_pPart, lab_uPart]
    · simp [List.filterMap_append, lab_idle]

lemma wf3 : (mkC C.depth (b3 C)).WellFormed := by
  apply mkC_wf C hC 2 (by norm_num) _ (b3_len C)
  · intro t _ L' hL'
    simp only [b3, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL'
    rcases hL' with rfl | rfl
    · exact der_pPart C t
    · exact der_uPart C t
  · intro t _ q l h; exact meas_mem_pPart _ q l h
  · intro t _; simp [b3, List.filterMap_append, lab_pPart, lab_uPart]

lemma wf4 (hk : 1 ≤ k) : (mkC C.depth (b4 C k)).WellFormed := by
  apply mkC_wf C hC (k + 1) (by omega) _ (b4_len C k hk)
  · intro t _ L' hL'
    simp only [b4, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
      List.mem_replicate] at hL'
    rcases hL' with rfl | rfl | h | ⟨_, rfl⟩
    · exact der_pPart C t
    · exact der_uPart C t
    · simp at h
    · exact Or.inr (Or.inl rfl)
  · intro t _ q l h; simp only [b4, List.cons_append, List.getD_cons_zero]; exact meas_mem_pPart _ q l h
  · intro t _
    simp only [b4, List.cons_append, List.flatten_cons, List.filterMap_append, lab_pPart, lab_uPart,
      List.nil_append]
    have : (List.replicate (k - 1) (idleLayer V)).flatten.filterMap Gate.measLabel? = [] := by
      induction (k - 1) with
      | zero => rfl
      | succ j ih => simp [List.replicate_succ, List.flatten_cons, List.filterMap_append, lab_idle, ih]
    rw [this, List.append_nil]

lemma wf5 (hk : 1 ≤ k) : (mkC C.depth (b5 C k col)).WellFormed := by
  apply mkC_wf C hC (k + 1) (by omega) _ (b5_len C k col)
  · intro t _ L' hL'
    simp only [b5, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hL'
    rcases hL' with rfl | ⟨α, rfl⟩
    · exact der_pPart C t
    · exact der_colPart C k col t α
  · intro t _ q l h; simp only [b5, List.getD_cons_zero]; exact meas_mem_pPart _ q l h
  · intro t _
    simp only [b5, List.flatten_cons, List.filterMap_append, lab_pPart]
    have : ((List.finRange k).map (colPart col (C.layerAt t))).flatten.filterMap Gate.measLabel? = [] := by
      rw [List.filterMap_eq_nil_iff]
      intro g hg
      obtain ⟨L', hL', hg'⟩ := List.mem_flatten.mp hg
      obtain ⟨α, _, rfl⟩ := List.mem_map.mp hL'
      have := lab_colPart col (C.layerAt t) α
      rw [List.filterMap_eq_nil_iff] at this
      exact this g hg'
    rw [this, List.append_nil]

end Spec

/-! the depth-2 substitution -/

noncomputable def Om (L : List (Gate V)) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∃ h ∈ L, pmiB h = false ∧ v ∈ h.support)

lemma mem_Om (L : List (Gate V)) (v : V) : v ∈ Om L ↔ ∃ h ∈ L, pmiB h = false ∧ v ∈ h.support := by
  unfold Om; simp

lemma pmi_support_nonempty (h : Gate V) (hb : pmiB h = true) : h.support.Nonempty := by
  cases h <;> simp_all [pmiB, Gate.support]

lemma up_pmi (h : Gate V) (hb : pmiB h = true) (x : Record) : Gate.unitaryPart x h = 1 := by
  cases h <;> simp_all [pmiB, Gate.unitaryPart]

section Sub2
variable (L : List (Gate V)) (hL : Circuit.IsPartitionLayer L)
include hL

lemma sub_nonpmi (h : Gate V) (hh : h ∈ L) (hb : pmiB h = false) : h.support ⊆ Om L := by
  intro v hv; exact (mem_Om L v).mpr ⟨h, hh, hb, hv⟩

lemma disj_pmi (h : Gate V) (hh : h ∈ L) (hb : pmiB h = true) : Disjoint h.support (Om L) := by
  rw [Finset.disjoint_left]
  intro v hv hvO
  obtain ⟨h', hh', hb', hv'⟩ := (mem_Om L v).mp hvO
  have hne : h ≠ h' := by intro e; rw [e] at hb; rw [hb] at hb'; exact Bool.noConfusion hb'
  exact Finset.disjoint_left.mp (pw_disj L hL.1 h hh h' hh' hne) hv hv'

lemma not_sub_pmi (h : Gate V) (hh : h ∈ L) (hb : pmiB h = true) : ¬ h.support ⊆ Om L := by
  intro hs
  obtain ⟨v, hv⟩ := pmi_support_nonempty h hb
  exact Finset.disjoint_left.mp (disj_pmi L hL h hh hb) hv (hs hv)

lemma idle_dich (q : V) (Ω : Finset V) :
    (Gate.idle q : Gate V).support ⊆ Ω ∨ Disjoint (Gate.idle q : Gate V).support Ω := by
  by_cases hq : q ∈ Ω
  · left; simp [Gate.support, hq]
  · right; simp [Gate.support, hq]

lemma dich_L (g : Gate V) (hg : g ∈ L) : g.support ⊆ Om L ∨ Disjoint g.support (Om L) := by
  cases hb : pmiB g
  · exact Or.inl (sub_nonpmi L hL g hg hb)
  · exact Or.inr (disj_pmi L hL g hg hb)

lemma unit_L (g : Gate V) (hg : g ∈ L) (hs : g.support ⊆ Om L) : g.IsUnitaryGate := by
  cases hb : pmiB g
  · exact not_pmi_unitary g hb
  · exact absurd hs (not_sub_pmi L hL g hg hb)

lemma dich_piece (b : Gate V → Bool) (g : Gate V) (hg : g ∈ L.flatMap (piece b)) :
    g.support ⊆ Om L ∨ Disjoint g.support (Om L) := by
  obtain ⟨h, hh, hgp⟩ := List.mem_flatMap.mp hg
  rcases (mem_piece b h g).mp hgp with ⟨_, rfl⟩ | ⟨_, q, _, rfl⟩
  · exact dich_L L hL g hh
  · exact idle_dich L hL q _

lemma unit_piece (b : Gate V → Bool) (g : Gate V) (hg : g ∈ L.flatMap (piece b))
    (hs : g.support ⊆ Om L) : g.IsUnitaryGate := by
  obtain ⟨h, hh, hgp⟩ := List.mem_flatMap.mp hg
  rcases (mem_piece b h g).mp hgp with ⟨_, rfl⟩ | ⟨_, q, _, rfl⟩
  · exact unit_L L hL g hh hs
  · trivial

end Sub2

lemma prod_filter_map (l : List (Gate V)) (p : Gate V → Bool) (f : Gate V → Op V) :
    ((l.filter p).map f).prod = (l.map (fun g => if p g then f g else 1)).prod := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    by_cases h : p a
    · simp [List.filter_cons, h, ih]
    · simp [List.filter_cons, h, ih]

lemma find_eq (l : List (Gate V)) (v : V) (g0 : Gate V) (hu : ∀ g ∈ l, v ∈ g.support → g = g0)
    (h0 : g0 ∈ l) (hv : v ∈ g0.support) :
    l.find? (fun g => decide (v ∈ g.support)) = some g0 := by
  induction l with
  | nil => simp at h0
  | cons a l ih =>
    by_cases ha : v ∈ a.support
    · have := hu a List.mem_cons_self ha
      subst this
      simp [List.find?_cons, ha]
    · simp only [List.find?_cons, ha, decide_false]
      have h0' : g0 ∈ l := by
        rcases List.mem_cons.mp h0 with rfl | h
        · exact absurd hv ha
        · exact h
      exact ih (fun g hg => hu g (List.mem_cons_of_mem _ hg)) h0'

lemma gate_find_block (L : List (Gate V)) (hL : Circuit.IsPartitionLayer L) (v : V) (hv : v ∉ Om L) :
    (pPart L).find? (fun g => decide (v ∈ g.support)) = L.find? (fun g => decide (v ∈ g.support)) ∧
    (uPart L).find? (fun g => decide (v ∈ g.support)) =
      (idleLayer V).find? (fun g => decide (v ∈ g.support)) := by
  obtain ⟨g0, hg0, hvg0⟩ := hL.2 v
  have hb0 : pmiB g0 = true := by
    cases hb : pmiB g0
    · exact absurd ((mem_Om L v).mpr ⟨g0, hg0, hb, hvg0⟩) hv
    · rfl
  have huL : ∀ g ∈ L, v ∈ g.support → g = g0 := by
    intro g hg hvg
    by_contra hne
    exact Finset.disjoint_left.mp (pw_disj L hL.1 g hg g0 hg0 hne) hvg hvg0
  constructor
  · rw [find_eq L v g0 huL hg0 hvg0, pPart_eq]
    apply find_eq _ v g0
    · intro g hg hvg
      obtain ⟨h, hh, hgp⟩ := List.mem_flatMap.mp hg
      rcases (mem_piece _ h g).mp hgp with ⟨_, rfl⟩ | ⟨hb, q, hq, rfl⟩
      · exact huL g hh hvg
      · simp only [Gate.support, Finset.mem_singleton] at hvg
        subst hvg
        exact absurd ((mem_Om L v).mpr ⟨h, hh, hb, hq⟩) hv
    · exact List.mem_flatMap.mpr ⟨g0, hg0, (mem_piece _ _ _).mpr (Or.inl ⟨hb0, rfl⟩)⟩
    · exact hvg0
  · have hidle : (idleLayer V).find? (fun g => decide (v ∈ g.support)) = some (Gate.idle v) := by
      apply find_eq _ v
      · intro g hg hvg
        obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
        simp only [Gate.support, Finset.mem_singleton] at hvg
        rw [hvg]
      · exact (mem_idleLayer _).mpr ⟨v, rfl⟩
      · simp [Gate.support]
    rw [hidle, uPart_eq]
    apply find_eq _ v
    · intro g hg hvg
      obtain ⟨h, hh, hgp⟩ := List.mem_flatMap.mp hg
      rcases (mem_piece _ h g).mp hgp with ⟨hb, rfl⟩ | ⟨_, q, hq, rfl⟩
      · simp only [Bool.not_eq_true'] at hb
        exact absurd ((mem_Om L v).mpr ⟨g, hh, hb, hvg⟩) hv
      · simp only [Gate.support, Finset.mem_singleton] at hvg
        rw [hvg]
    · refine List.mem_flatMap.mpr ⟨g0, hg0, (mem_piece _ _ _).mpr (Or.inr ⟨by simp [hb0], v, hvg0, rfl⟩)⟩
    · simp [Gate.support]

lemma region2 (A : Circuit V) (R : Rect V) (hΔ : R.Δ = 2) (x : Record) :
    regionOp A R x =
      (((A.layerAt (R.t + 1)).map (fun g => if decide (g.support ⊆ R.Ω) then Gate.unitaryPart x g else 1)).prod) *
      (((A.layerAt R.t).map (fun g => if decide (g.support ⊆ R.Ω) then Gate.unitaryPart x g else 1)).prod) := by
  unfold regionOp
  rw [hΔ]
  simp [List.range_succ, prod_filter_map]

lemma prod_idle_one (Ω : Finset V) (x : Record) :
    ((idleLayer V).map (fun g => if decide (g.support ⊆ Ω) then Gate.unitaryPart x g else 1)).prod = 1 := by
  apply List.prod_eq_one
  intro a ha
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
  obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
  split_ifs <;> rfl

lemma prod_pPart_one (L : List (Gate V)) (Ω : Finset V) (x : Record) :
    ((pPart L).map (fun g => if decide (g.support ⊆ Ω) then Gate.unitaryPart x g else 1)).prod = 1 := by
  unfold pPart
  rw [prod_flatMap]
  apply List.prod_eq_one
  intro a ha
  obtain ⟨h, _, rfl⟩ := List.mem_map.mp ha
  split_ifs with hb
  · rw [single_prod]; split_ifs
    · exact up_pmi h hb x
    · rfl
  · apply List.prod_eq_one
    intro b hb'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨q, _, rfl⟩ := (mem_idles g h).mp hg
    split_ifs <;> rfl

lemma prod_uPart_eq (L : List (Gate V)) (Ω : Finset V) (x : Record) :
    ((uPart L).map (fun g => if decide (g.support ⊆ Ω) then Gate.unitaryPart x g else 1)).prod =
      (L.map (fun g => if decide (g.support ⊆ Ω) then Gate.unitaryPart x g else 1)).prod := by
  unfold uPart
  rw [prod_flatMap]
  congr 1
  apply List.map_congr_left
  intro h _
  by_cases hb : pmiB h = true
  · rw [if_pos hb]
    have e1 : (if decide (h.support ⊆ Ω) = true then Gate.unitaryPart x h else 1) = 1 := by
      split_ifs <;> simp [up_pmi h hb x]
    rw [e1]
    apply List.prod_eq_one
    intro b hb'
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨q, _, rfl⟩ := (mem_idles g h).mp hg
    split_ifs <;> rfl
  · rw [if_neg hb]
    exact single_prod h _

theorem sub2 (C : Circuit V) (hC : C.WellFormed) (chg : ℕ → Prop) [DecidablePred chg]
    (fA fB : ℕ → List (List (Gate V))) (hA : ∀ t, (fA t).length = 2) (hB : ∀ t, (fB t).length = 2)
    (hch : ∀ t, chg t → fA t = [C.layerAt t, idleLayer V] ∧
      fB t = [pPart (C.layerAt t), uPart (C.layerAt t)])
    (hun : ∀ t, ¬ chg t → fA t = fB t)
    (hsep : ∀ t t', chg t → chg t' → t ≠ t' → t + 2 ≤ t' ∨ t' + 2 ≤ t) :
    IsSubstitutionMove 2 (mkC C.depth fA) (mkC C.depth fB) := by
  classical
  set D := C.depth with hD
  set T : List ℕ := (List.range D).filter (fun t => decide (chg t)) with hT
  have hTnd : T.Nodup := List.Nodup.filter _ List.nodup_range
  have hTmem : ∀ t, t ∈ T ↔ t < D ∧ chg t := by
    intro t; simp [hT]
  let R : Fin T.length → Rect V := fun j => ⟨Om (C.layerAt T[j]), 2 * T[j], 2⟩
  have hjD : ∀ j : Fin T.length, T[j] < D ∧ chg T[j] := fun j => (hTmem _).mp (List.getElem_mem _)
  have lA0 : ∀ t, t < D → (mkC D fA).layerAt (2 * t) = (fA t).getD 0 [] := by
    intro t ht; have := mkC_layerAt D 2 fA hA t 0 ht (by norm_num); simpa using this
  have lA1 : ∀ t, t < D → (mkC D fA).layerAt (2 * t + 1) = (fA t).getD 1 [] :=
    fun t ht => mkC_layerAt D 2 fA hA t 1 ht (by norm_num)
  have lB0 : ∀ t, t < D → (mkC D fB).layerAt (2 * t) = (fB t).getD 0 [] := by
    intro t ht; have := mkC_layerAt D 2 fB hB t 0 ht (by norm_num); simpa using this
  have lB1 : ∀ t, t < D → (mkC D fB).layerAt (2 * t + 1) = (fB t).getD 1 [] :=
    fun t ht => mkC_layerAt D 2 fB hB t 1 ht (by norm_num)
  refine ⟨by rw [mkC_depth D 2 fA hA, mkC_depth D 2 fB hB], T.length, R, ?_, ?_, ?_, ?_⟩
  · intro i j hij s v ⟨hi, hj⟩
    have hne : T[i] ≠ T[j] := by
      intro h
      exact hij (Fin.ext ((List.Nodup.getElem_inj_iff hTnd).mp h))
    have := hsep T[i] T[j] (hjD i).2 (hjD j).2 hne
    simp only [Rect.Mem, R] at hi hj
    omega
  · intro j
    obtain ⟨htD, hct⟩ := hjD j
    obtain ⟨eA, eB⟩ := hch _ hct
    have hLp := (hC.1 T[j] htD).1
    have hs2 : ∀ s, 2 * T[j] ≤ s → s < 2 * T[j] + 2 → s = 2 * T[j] ∨ s = 2 * T[j] + 1 := by
      intro s h1 h2; omega
    refine ⟨⟨⟨(by show (1:ℕ) ≤ 2; norm_num), ?_, ?_⟩, ?_⟩, ⟨⟨(by show (1:ℕ) ≤ 2; norm_num), ?_, ?_⟩, ?_⟩,
      (by show (2:ℕ) ≤ 2; norm_num)⟩
    · show 2 * T[j] + 2 ≤ (mkC D fA).depth
      rw [mkC_depth D 2 fA hA]; omega
    · intro s h1 h2 g hg
      rcases hs2 s h1 h2 with rfl | rfl
      · rw [lA0 _ htD, eA] at hg
        exact dich_L _ hLp g hg
      · rw [lA1 _ htD, eA] at hg
        obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
        exact idle_dich _ hLp q _
    · intro s h1 h2 g hg hsub
      rcases hs2 s h1 h2 with rfl | rfl
      · rw [lA0 _ htD, eA] at hg
        exact unit_L _ hLp g hg hsub
      · rw [lA1 _ htD, eA] at hg
        obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
        trivial
    · show 2 * T[j] + 2 ≤ (mkC D fB).depth
      rw [mkC_depth D 2 fB hB]; omega
    · intro s h1 h2 g hg
      rcases hs2 s h1 h2 with rfl | rfl
      · rw [lB0 _ htD, eB] at hg
        simp only [List.getD_cons_zero] at hg
        rw [pPart_eq] at hg
        exact dich_piece _ hLp _ g hg
      · rw [lB1 _ htD, eB] at hg
        simp only [List.getD_cons_succ, List.getD_cons_zero] at hg
        rw [uPart_eq] at hg
        exact dich_piece _ hLp _ g hg
    · intro s h1 h2 g hg hsub
      rcases hs2 s h1 h2 with rfl | rfl
      · rw [lB0 _ htD, eB] at hg
        simp only [List.getD_cons_zero] at hg
        rw [pPart_eq] at hg
        exact unit_piece _ hLp _ g hg hsub
      · rw [lB1 _ htD, eB] at hg
        simp only [List.getD_cons_succ, List.getD_cons_zero] at hg
        rw [uPart_eq] at hg
        exact unit_piece _ hLp _ g hg hsub
  · intro j x ρ
    obtain ⟨htD, hct⟩ := hjD j
    obtain ⟨eA, eB⟩ := hch _ hct
    congr 1
    rw [region2 _ _ rfl, region2 _ _ rfl]
    show _ = _
    simp only [R]
    rw [lA0 _ htD, lA1 _ htD, lB0 _ htD, lB1 _ htD, eA, eB]
    simp only [List.getD_cons_zero, List.getD_cons_succ]
    rw [prod_idle_one, prod_pPart_one, prod_uPart_eq, Matrix.one_mul, Matrix.mul_one]
  · intro s v hv
    simp only [Circuit.gateAt]
    by_cases hsD : s / 2 < D
    · set t := s / 2 with ht
      have hs : s = 2 * t + s % 2 := by omega
      by_cases hct : chg t
      · obtain ⟨j, hj⟩ : ∃ j : Fin T.length, T[j] = t := by
          obtain ⟨i, hi, hit⟩ := List.mem_iff_getElem.mp ((hTmem t).mpr ⟨hsD, hct⟩)
          exact ⟨⟨i, hi⟩, hit⟩
        have hvO : v ∉ Om (C.layerAt t) := by
          intro hvO
          apply hv j
          simp only [Rect.InOps, R, hj]
          refine ⟨by omega, by omega, hvO⟩
        obtain ⟨eA, eB⟩ := hch _ hct
        have hb := gate_find_block (C.layerAt t) (hC.1 t hsD).1 v hvO
        rcases Nat.mod_two_eq_zero_or_one s with h0 | h1
        · rw [show s = 2 * t by omega, lA0 _ hsD, lB0 _ hsD, eA, eB]
          simpa using hb.1
        · rw [show s = 2 * t + 1 by omega, lA1 _ hsD, lB1 _ hsD, eA, eB]
          simpa using hb.2
      · have e := hun t hct
        rw [mkC_layerAt' D 2 (by norm_num) fA hA, mkC_layerAt' D 2 (by norm_num) fB hB, if_pos hsD,
          if_pos hsD, e]
    · rw [mkC_layerAt' D 2 (by norm_num) fA hA, mkC_layerAt' D 2 (by norm_num) fB hB, if_neg hsD,
        if_neg hsD]

/-! the depth-k substitution -/

lemma b4_get (C : Circuit V) (k : ℕ) (t i : ℕ) (hi : i < k) :
    (b4 C k t).getD (1 + i) [] = if i = 0 then uPart (C.layerAt t) else idleLayer V := by
  unfold b4
  split_ifs with h
  · subst h; rfl
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    rw [show 1 + (i' + 1) = i' + 2 by omega]
    simp only [List.cons_append, List.getD_cons_succ]
    rw [List.getD_eq_getElem _ _ (by simp; omega)]
    simp

lemma b5_get (C : Circuit V) (k : ℕ) (col : Gate V → Fin k) (t i : ℕ) (hi : i < k) :
    (b5 C k col t).getD (1 + i) [] = colPart col (C.layerAt t) ⟨i, hi⟩ := by
  unfold b5
  rw [show 1 + i = i + 1 by omega, List.getD_cons_succ,
    List.getD_eq_getElem _ _ (by simp; exact hi)]
  simp

lemma prod_list_range_one (k : ℕ) (hk : 1 ≤ k) (F : ℕ → Op V) (hF : ∀ i, 1 ≤ i → i < k → F i = 1) :
    ((List.range k).map F).reverse.prod = F 0 := by
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  rw [List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map, List.reverse_cons, List.prod_append, List.prod_cons,
    List.prod_nil, Matrix.mul_one]
  rw [List.prod_eq_one, Matrix.one_mul]
  intro a ha
  rw [List.mem_reverse] at ha
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ha
  exact hF _ (by simp) (by simp at hi ⊢; omega)

theorem subk (C : Circuit V) (hC : C.WellFormed) (k : ℕ) (hk : 1 ≤ k) (col : Gate V → Fin k) :
    IsSubstitutionMove k (mkC C.depth (b4 C k)) (mkC C.depth (b5 C k col)) := by
  classical
  set D := C.depth with hD
  have hA := b4_len C k hk
  have hB := b5_len C k col
  let R : Fin D → Rect V := fun j => ⟨Finset.univ, (k + 1) * j + 1, k⟩
  have lA : ∀ t i, t < D → i < k → (mkC D (b4 C k)).layerAt ((k + 1) * t + 1 + i) =
      if i = 0 then uPart (C.layerAt t) else idleLayer V := by
    intro t i ht hi
    rw [Nat.add_assoc, mkC_layerAt D (k + 1) _ hA t (1 + i) ht (by omega), b4_get C k t i hi]
  have lB : ∀ t i (hi : i < k), t < D → (mkC D (b5 C k col)).layerAt ((k + 1) * t + 1 + i) =
      colPart col (C.layerAt t) ⟨i, hi⟩ := by
    intro t i hi ht
    rw [Nat.add_assoc, mkC_layerAt D (k + 1) _ hB t (1 + i) ht (by omega), b5_get C k col t i hi]
  refine ⟨by rw [mkC_depth D (k + 1) _ hA, mkC_depth D (k + 1) _ hB], D, R, ?_, ?_, ?_, ?_⟩
  · intro i j hij s v ⟨hi, hj⟩
    simp only [Rect.Mem, R] at hi hj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have := Nat.mul_le_mul_left (k + 1) (show (i : ℕ) + 1 ≤ j by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · have := Nat.mul_le_mul_left (k + 1) (show (j : ℕ) + 1 ≤ i by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
  · intro j
    have hjD := j.2
    have hdep : (k + 1) * (j : ℕ) + 1 + k ≤ (k + 1) * D := by
      have := Nat.mul_le_mul_left (k + 1) (show (j : ℕ) + 1 ≤ D by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    have hsplit : ∀ s, (k + 1) * (j : ℕ) + 1 ≤ s → s < (k + 1) * (j : ℕ) + 1 + k →
        ∃ i, i < k ∧ s = (k + 1) * (j : ℕ) + 1 + i := by
      intro s h1 h2; exact ⟨s - ((k + 1) * j + 1), by omega, by omega⟩
    refine ⟨⟨⟨hk, ?_, ?_⟩, ?_⟩, ⟨⟨hk, ?_, ?_⟩, ?_⟩, le_rfl⟩
    · show (k + 1) * (j : ℕ) + 1 + k ≤ (mkC D (b4 C k)).depth
      rw [mkC_depth D (k + 1) _ hA]; exact hdep
    · intro s _ _ g _; left; exact Finset.subset_univ _
    · intro s h1 h2 g hg _
      obtain ⟨i, hi, rfl⟩ := hsplit s h1 h2
      rw [lA j i hjD hi] at hg
      split_ifs at hg
      · rw [uPart_eq] at hg
        obtain ⟨h, _, hgp⟩ := List.mem_flatMap.mp hg
        rcases (mem_piece _ h g).mp hgp with ⟨hb, rfl⟩ | ⟨_, q, _, rfl⟩
        · exact not_pmi_unitary g (by simpa using hb)
        · trivial
      · obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg; trivial
    · show (k + 1) * (j : ℕ) + 1 + k ≤ (mkC D (b5 C k col)).depth
      rw [mkC_depth D (k + 1) _ hB]; exact hdep
    · intro s _ _ g _; left; exact Finset.subset_univ _
    · intro s h1 h2 g hg _
      obtain ⟨i, hi, rfl⟩ := hsplit s h1 h2
      rw [lB j i hi hjD, colPart_eq] at hg
      obtain ⟨h, _, hgp⟩ := List.mem_flatMap.mp hg
      rcases (mem_piece _ h g).mp hgp with ⟨hb, rfl⟩ | ⟨_, q, _, rfl⟩
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
        exact not_pmi_unitary g hb.1
      · trivial
  · intro j x ρ
    have hjD := j.2
    congr 1
    have hL := hC.1 j hjD
    have hcomm : ∀ g ∈ C.layerAt j, ∀ h ∈ C.layerAt j,
        Commute (Gate.unitaryPart x g) (Gate.unitaryPart x h) :=
      layer_comm _ hL.1.1 _ (fun g hg => up_supp C j g (hL.2 g hg) x)
    have hfilt : ∀ l : List (Gate V), ((l.filter fun g => decide (g.support ⊆ (Finset.univ : Finset V))).map
        (Gate.unitaryPart x)).prod = (l.map (Gate.unitaryPart x)).prod := by
      intro l; congr 2; exact List.filter_eq_self.mpr (fun g _ => by simp)
    unfold regionOp
    simp only [R, hfilt]
    -- the A side
    rw [prod_list_range_one k hk _ (by
      intro i hi hik
      rw [lA j i hjD hik, if_neg (by omega)]
      apply List.prod_eq_one
      intro a ha
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
      rfl)]
    rw [show (k + 1) * (j : ℕ) + 1 + 0 = (k + 1) * (j : ℕ) + 1 + 0 from rfl, lA j 0 hjD (by omega),
      if_pos rfl, uPart_up]
    -- the B side
    have hBl : (List.range k).map (fun i => ((mkC D (b5 C k col)).layerAt ((k + 1) * (j : ℕ) + 1 + i)).map
        (Gate.unitaryPart x) |>.prod) = (List.finRange k).map (fun α =>
          ((C.layerAt j).map (fun g => if pmiB g then 1 else if col g = α then Gate.unitaryPart x g
            else 1)).prod) := by
      rw [← List.map_coe_finRange_eq_range, List.map_map]
      apply List.map_congr_left
      intro α _
      simp only [Function.comp]
      rw [lB j α.val α.2 hjD, colPart_up]
    rw [hBl]
    have hdec := layer_decomp col (C.layerAt j) (Gate.unitaryPart x) hcomm
    have e1 : ((C.layerAt j).map (fun g => if pmiB g then Gate.unitaryPart x g else 1)).prod = 1 := by
      apply List.prod_eq_one
      intro a ha
      obtain ⟨g, _, rfl⟩ := List.mem_map.mp ha
      split_ifs with hb
      · exact up_pmi g hb x
      · rfl
    have e2 : ((C.layerAt j).map (fun g => if pmiB g then 1 else Gate.unitaryPart x g)).prod =
        ((C.layerAt j).map (Gate.unitaryPart x)).prod := by
      congr 1
      apply List.map_congr_left
      intro g _
      split_ifs with hb
      · exact (up_pmi g hb x).symm
      · rfl
    rw [e2, hdec, e1, Matrix.mul_one, List.map_reverse]
  · intro s v hv
    simp only [Circuit.gateAt]
    by_cases hsD : s / (k + 1) < D
    · set t := s / (k + 1) with ht
      have hs : s = (k + 1) * t + s % (k + 1) := (Nat.div_add_mod s (k + 1)).symm
      have hmod : s % (k + 1) = 0 := by
        by_contra hne
        apply hv ⟨t, hsD⟩
        simp only [Rect.InOps, R]
        have := Nat.mod_lt s (show 0 < k + 1 by omega)
        refine ⟨by omega, by omega, Finset.mem_univ v⟩
      rw [mkC_layerAt' D (k + 1) (by omega) _ hA, mkC_layerAt' D (k + 1) (by omega) _ hB, if_pos hsD,
        if_pos hsD, hmod]
      simp [b4, b5]
    · rw [mkC_layerAt' D (k + 1) (by omega) _ hA, mkC_layerAt' D (k + 1) (by omega) _ hB, if_neg hsD,
        if_neg hsD]

noncomputable def PP (C : Circuit V) (f : ℕ → V → Pauli) (r : Record) (yy : ℕ → V → Fin 2)
    (k : ℕ) : Op V :=
  ((List.range k).map (fun t => pauliOp (f t) * layerKraus (C.layerAt t) r (yy t))).reverse.prod

lemma PP_zero (C : Circuit V) (f : ℕ → V → Pauli) (r : Record) (yy : ℕ → V → Fin 2) :
    PP C f r yy 0 = 1 := by simp [PP]

lemma PP_succ (C : Circuit V) (f : ℕ → V → Pauli) (r : Record) (yy : ℕ → V → Fin 2) (k : ℕ) :
    PP C f r yy (k + 1) = (pauliOp (f k) * layerKraus (C.layerAt k) r (yy k)) * PP C f r yy k := by
  simp [PP, List.range_succ, List.map_append, List.reverse_append]

lemma noisyKraus_eq_PP (C : Circuit V) (F : Fault C.depth V) (r : Record)
    (y : Fin C.depth → V → Fin 2) :
    C.noisyKraus F r y = PP C (fun t v => F.at t v) r
      (fun t v => if h : t < C.depth then y ⟨t, h⟩ v else 0) C.depth := by
  unfold Circuit.noisyKraus PP
  congr 2
  rw [← List.map_coe_finRange_eq_range, List.map_map]
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_apply, Fault.at, dif_pos t.2]


lemma tensorOp_one : tensorOp (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = (1 : Op V) := by
  ext i j
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases h : i = j
  · subst h; simp
  · rw [if_neg h, if_neg]
    intro h'
    exact h (funext fun v => h' v (Finset.mem_univ v))

lemma pauliOp_I : pauliOp (fun _ : V => Pauli.I) = 1 := by
  unfold pauliOp
  convert tensorOp_one (V := V) using 2
  funext v
  simp [Pauli.mat, Pauli.I]

lemma PP_add (C : Circuit V) (f : ℕ → V → Pauli) (r : Record) (yy : ℕ → V → Fin 2) (a b : ℕ) :
    PP C f r yy (a + b) = ((List.range b).map (fun i => pauliOp (f (a + i)) *
      layerKraus (C.layerAt (a + i)) r (yy (a + i)))).reverse.prod * PP C f r yy a := by
  unfold PP
  rw [List.range_add, List.map_append, List.reverse_append, List.prod_append, List.map_map]
  rfl

lemma prep_mem_pPart (L : List (Gate V)) (v : V) : Gate.prep v ∈ pPart L ↔ Gate.prep v ∈ L := by
  rw [pPart_eq]
  constructor
  · intro h
    obtain ⟨h0, hh0, hp⟩ := List.mem_flatMap.mp h
    rcases (mem_piece _ h0 _).mp hp with ⟨_, e⟩ | ⟨_, q, _, e⟩
    · rw [e]; exact hh0
    · cases e
  · intro h
    exact List.mem_flatMap.mpr ⟨_, h, (mem_piece _ _ _).mpr (Or.inl ⟨rfl, rfl⟩)⟩

lemma prep_not_colPart {k : ℕ} (col : Gate V → Fin k) (L : List (Gate V)) (α : Fin k) (v : V) :
    Gate.prep v ∉ colPart col L α := by
  rw [colPart_eq]
  intro h
  obtain ⟨h0, _, hp⟩ := List.mem_flatMap.mp h
  rcases (mem_piece _ h0 _).mp hp with ⟨hb, e⟩ | ⟨_, q, _, e⟩
  · subst e; simp [pmiB] at hb
  · cases e

/-! the channel -/

section Chan
variable (C : Circuit V) (hC : C.WellFormed) (k : ℕ) (hk : 1 ≤ k) (col : Gate V → Fin k)
include hC

lemma block_kraus (n : ℕ) (hn : n < C.depth) (r : Record) (yn : V → Fin 2) :
    layerKraus (C.layerAt n) r yn =
      ((List.finRange k).reverse.map (fun α => layerKraus (colPart col (C.layerAt n) α) r 0)).prod *
        layerKraus (pPart (C.layerAt n)) r yn := by
  have hL := hC.1 n hn
  have hcomm := layer_comm _ hL.1.1 (Gate.kraus r yn) (fun g hg => kraus_supp C n g (hL.2 g hg) r yn)
  have e1 : (List.finRange k).reverse.map (fun α => layerKraus (colPart col (C.layerAt n) α) r 0) =
      (List.finRange k).reverse.map (fun α => ((C.layerAt n).map (fun g => if pmiB g then 1
        else if col g = α then Gate.kraus r yn g else 1)).prod) := by
    apply List.map_congr_left
    intro α _
    rw [colPart_kraus]
    congr 1
    apply List.map_congr_left
    intro g _
    cases hb : pmiB g
    · simp only [Bool.false_eq_true, if_false]
      split_ifs
      · exact kraus_y_free g hb r 0 yn
      · rfl
    · simp
  rw [e1, pPart_kraus]
  exact layer_decomp col _ _ hcomm

lemma lab5 (t : ℕ) : ((b5 C k col t).flatten).filterMap Gate.measLabel? =
    (C.layerAt t).filterMap Gate.measLabel? := by
  simp only [b5, List.flatten_cons, List.filterMap_append, lab_pPart]
  have : ((List.finRange k).map (colPart col (C.layerAt t))).flatten.filterMap Gate.measLabel? = [] := by
    rw [List.filterMap_eq_nil_iff]
    intro g hg
    obtain ⟨L', hL', hg'⟩ := List.mem_flatten.mp hg
    obtain ⟨α, _, rfl⟩ := List.mem_map.mp hL'
    have := lab_colPart col (C.layerAt t) α
    rw [List.filterMap_eq_nil_iff] at this
    exact this g hg'
  rw [this, List.append_nil]

include hk

lemma PP_blocks (r : Record) (y : Fin C.depth → V → Fin 2) (yy' : ℕ → V → Fin 2)
    (hy0 : ∀ n (hn : n < C.depth), yy' ((k + 1) * n) = y ⟨n, hn⟩)
    (hy1 : ∀ n i, n < C.depth → 1 ≤ i → i < k + 1 → yy' ((k + 1) * n + i) = 0) :
    ∀ n, n ≤ C.depth → PP (mkC C.depth (b5 C k col)) (fun _ _ => Pauli.I) r yy' ((k + 1) * n) =
      PP C (fun _ _ => Pauli.I) r (fun t v => if h : t < C.depth then y ⟨t, h⟩ v else 0) n := by
  intro n
  induction n with
  | zero => intro _; simp [PP_zero]
  | succ n ih =>
    intro hn
    have hnD : n < C.depth := by omega
    rw [show (k + 1) * (n + 1) = (k + 1) * n + (k + 1) by ring, PP_add, PP_succ, ih (by omega)]
    congr 1
    rw [pauliOp_I, Matrix.one_mul]
    simp only [pauliOp_I, Matrix.one_mul]
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      Matrix.mul_one, Nat.add_zero]
    have hlay0 : (mkC C.depth (b5 C k col)).layerAt ((k + 1) * n) = pPart (C.layerAt n) := by
      have := mkC_layerAt C.depth (k + 1) _ (b5_len C k col) n 0 hnD (by omega)
      rw [Nat.add_zero] at this
      rw [this]; rfl
    have hyn : (fun v => if h : n < C.depth then y ⟨n, h⟩ v else 0) = y ⟨n, hnD⟩ := by
      funext v; rw [dif_pos hnD]
    rw [hlay0, hy0 n hnD, hyn, block_kraus C hC k col n hnD r (y ⟨n, hnD⟩)]
    congr 1
    rw [List.map_map, ← List.map_coe_finRange_eq_range, List.map_map, ← List.map_reverse]
    congr 1
    apply List.map_congr_left
    intro α _
    simp only [Function.comp]
    have hl := mkC_layerAt C.depth (k + 1) _ (b5_len C k col) n (1 + α.val) hnD (by omega)
    rw [b5_get C k col n α.val α.2] at hl
    rw [show (k + 1) * n + (α.val + 1) = (k + 1) * n + (1 + α.val) by ring, hl,
      hy1 n (1 + α.val) hnD (by omega) (by omega)]

theorem chan_eq : (mkC C.depth (b5 C k col)).channel = C.channel := by
  classical
  set C' := mkC C.depth (b5 C k col) with hC'
  set D := C.depth with hD
  have hdp : C'.depth = (k + 1) * D := mkC_depth D (k + 1) _ (b5_len C k col)
  have hML : C'.measLabels = C.measLabels := by
    unfold Circuit.measLabels
    rw [hC', mkC_measLabelList C _ (fun t _ => lab5 C hC k col t)]
  let Φ : (C.measLabels → Fin 2) → (C'.measLabels → Fin 2) :=
    fun z l' => z ⟨l'.1, by rw [← hML]; exact l'.2⟩
  have hΦ : Function.Bijective Φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro z z' h
      funext l
      have := congrFun h ⟨l.1, by rw [hML]; exact l.2⟩
      exact this
    · simp only [Fintype.card_fun, Fintype.card_coe, hML]
  have hext : ∀ z, C'.extLabels (Φ z) = C.extLabels z := by
    intro z
    funext l
    simp only [Circuit.extLabels]
    by_cases hl : l ∈ C.measLabels
    · have hl' : l ∈ C'.measLabels := by rw [hML]; exact hl
      rw [dif_pos hl, dif_pos hl']
    · have hl' : l ∉ C'.measLabels := by rw [hML]; exact hl
      rw [dif_neg hl, dif_neg hl']
  have hbound : ∀ s : Fin C'.depth, (s : ℕ) / (k + 1) < D := by
    intro s
    apply Nat.div_lt_of_lt_mul
    exact lt_of_lt_of_eq s.2 hdp
  let e : (Fin D → V → Fin 2) → (Fin C'.depth → V → Fin 2) := fun y s v =>
    if (s : ℕ) % (k + 1) = 0 then y ⟨(s : ℕ) / (k + 1), hbound s⟩ v else 0
  have hsD : ∀ t : Fin D, (k + 1) * (t : ℕ) < C'.depth := by
    intro t
    rw [hdp]
    have := Nat.mul_le_mul_left (k + 1) (show (t : ℕ) + 1 ≤ D by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  have he_at : ∀ y (t : Fin D) v, e y ⟨(k + 1) * t, hsD t⟩ v = y t v := by
    intro y t v
    simp only [e]
    rw [if_pos (Nat.mul_mod_right _ _)]
    have h' : (⟨((k + 1) * (t : ℕ)) / (k + 1), hbound ⟨(k + 1) * t, hsD t⟩⟩ : Fin D) = t :=
      Fin.ext (Nat.mul_div_cancel_left _ (Nat.succ_pos k))
    rw [h']
  have he_inj : Function.Injective e := by
    intro y1 y2 h
    funext t v
    rw [← he_at y1 t v, ← he_at y2 t v, h]
  have hlayP : ∀ t, t < D → C'.layerAt ((k + 1) * t) = pPart (C.layerAt t) := by
    intro t ht
    have := mkC_layerAt D (k + 1) _ (b5_len C k col) t 0 ht (by omega)
    rw [Nat.add_zero] at this
    rw [this]; rfl
  have hlayU : ∀ s : ℕ, s < C'.depth → s % (k + 1) ≠ 0 →
      ∃ α, C'.layerAt s = colPart col (C.layerAt (s / (k + 1))) α := by
    intro s hs hm
    have ht : s / (k + 1) < D := by apply Nat.div_lt_of_lt_mul; rw [← hdp]; exact hs
    have hi : s % (k + 1) - 1 < k := by have := Nat.mod_lt s (show 0 < k + 1 by omega); omega
    refine ⟨⟨s % (k + 1) - 1, hi⟩, ?_⟩
    have := mkC_layerAt D (k + 1) _ (b5_len C k col) (s / (k + 1)) (1 + (s % (k + 1) - 1)) ht
      (by omega)
    rw [b5_get C k col _ _ hi, show 1 + (s % (k + 1) - 1) = s % (k + 1) by omega,
      Nat.div_add_mod] at this
    exact this
  have hrange : ∀ y' : Fin C'.depth → V → Fin 2, (∀ s v, y' s v ≠ 0 → C'.IsPrepAt s v) →
      ∃ y, e y = y' := by
    intro y' hy'
    refine ⟨fun t v => y' ⟨(k + 1) * t, hsD t⟩ v, ?_⟩
    funext s v
    simp only [e]
    split_ifs with hm
    · congr 1
      apply Fin.ext
      simp only
      exact Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)
    · by_contra hne
      have hp := hy' s v (Ne.symm hne)
      obtain ⟨α, hα⟩ := hlayU s s.2 hm
      unfold Circuit.IsPrepAt at hp
      rw [hα] at hp
      exact prep_not_colPart col _ α v hp
  have hcons : ∀ y : Fin D → V → Fin 2,
      (∀ s v, e y s v ≠ 0 → C'.IsPrepAt s v) ↔ (∀ t v, y t v ≠ 0 → C.IsPrepAt t v) := by
    intro y
    constructor
    · intro h t v hne
      have := h ⟨(k + 1) * t, hsD t⟩ v (by rw [he_at]; exact hne)
      unfold Circuit.IsPrepAt at this ⊢
      rw [hlayP t t.2, prep_mem_pPart] at this
      exact this
    · intro h s v hne
      simp only [e] at hne
      split_ifs at hne with hm
      · have hp := h _ v hne
        unfold Circuit.IsPrepAt at hp ⊢
        have hs : (s : ℕ) = (k + 1) * ((s : ℕ) / (k + 1)) := by
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hm)]
        rw [hs, hlayP _ (hbound s), prep_mem_pPart]
        exact hp
      · exact absurd rfl hne
  have hfone : ∀ n : ℕ, (fun t v => (Fault.one n V).at t v) = fun _ _ => Pauli.I := by
    intro n
    funext t v
    simp only [Fault.at, Fault.one]
    split_ifs <;> rfl
  funext ρ
  unfold Circuit.channel Circuit.noisyChannel Circuit.noisyBranch
  rw [← hΦ.sum_comp]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have hsum : ∀ G : (Fin C'.depth → V → Fin 2) → Op V, (∀ y', G y' ≠ 0 → ∃ y, e y = y') →
      ∑ y', G y' = ∑ y, G (e y) := by
    intro G hG
    rw [← Finset.sum_image (fun a _ b _ h => he_inj h)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y' _ hy'
    by_contra hne
    obtain ⟨y, rfl⟩ := hG y' hne
    exact hy' (Finset.mem_image_of_mem e (Finset.mem_univ y))
  rw [hsum _ (by
    intro y' hy'
    split_ifs at hy' with hc
    · exact hrange y' hc
    · exact absurd rfl hy')]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hK : C'.noisyKraus (Fault.one _ V) (C'.extLabels (Φ z)) (e y) =
      C.noisyKraus (Fault.one _ V) (C.extLabels z) y := by
    rw [noisyKraus_eq_PP, noisyKraus_eq_PP, hfone, hfone, hext]
    rw [congrArg (PP C' (fun _ _ => Pauli.I) (C.extLabels z) _) hdp]
    apply PP_blocks C hC k hk col (C.extLabels z) y
    · intro n hn
      funext v
      have h1 : (k + 1) * n < C'.depth := hsD ⟨n, hn⟩
      rw [dif_pos h1]
      exact he_at y ⟨n, hn⟩ v
    · intro n i hn hi1 hi2
      funext v
      split_ifs with h1
      · simp only [e]
        rw [if_neg]
        · rfl
        · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hi2]; omega
      · rfl
    · exact le_rfl
  rw [hK]
  by_cases hc : ∀ t v, y t v ≠ 0 → C.IsPrepAt t v
  · rw [if_pos ((hcons y).mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc ((hcons y).mp h)), if_neg hc]

end Chan

/-! inflation moves -/

lemma flatten_map_single (l : List ℕ) (f : ℕ → List (Gate V)) :
    (l.map (fun t => [f t])).flatten = l.map f := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatten_cons, ih]

lemma infl1 (C : Circuit V) : IsInflationMove 1 C (mkC C.depth (b1 C)) := by
  refine ⟨(List.range C.depth).map (fun t => [C.layerAt t]), ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb
    simp
  · rw [flatten_map_single, ← layers_eq' C]
  · simp only [mkC, List.flatMap_def, List.map_map]
    rfl

lemma infl4 (C : Circuit V) (k : ℕ) : IsInflationMove (k - 1) (mkC C.depth (b3 C)) (mkC C.depth (b4 C k)) := by
  refine ⟨(List.range C.depth).map (b3 C), ?_, ?_, ?_⟩
  · intro b hb
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb
    simp [b3]
  · simp only [mkC, List.flatMap_def]
  · simp only [mkC, List.flatMap_def, List.map_map]
    rfl

lemma mem_piece' (b : Gate V → Bool) (L : List (Gate V)) (g : Gate V) (hg : g ∈ L.flatMap (piece b)) :
    ∃ h ∈ L, (b h = true ∧ g = h) ∨ (∃ q, g = Gate.idle q) := by
  obtain ⟨h, hh, hgp⟩ := List.mem_flatMap.mp hg
  rcases (mem_piece b h g).mp hgp with ⟨hb, rfl⟩ | ⟨_, q, _, rfl⟩
  · exact ⟨g, hh, Or.inl ⟨hb, rfl⟩⟩
  · exact ⟨h, hh, Or.inr ⟨q, rfl⟩⟩

end F531

namespace F536
open F531

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! permutation operators -/

def permOp (σ : Equiv.Perm V) : Op V := Matrix.of fun i j => if (fun v => i (σ v)) = j then 1 else 0

lemma permOp_apply (σ : Equiv.Perm V) (i j : V → Fin 2) :
    permOp σ i j = if (fun v => i (σ v)) = j then 1 else 0 := rfl

lemma permOp_mul (σ τ : Equiv.Perm V) : permOp (σ * τ) = permOp σ * permOp τ := by
  ext i j
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun v => i (σ v))]
  · rw [permOp_apply, permOp_apply, permOp_apply, if_pos rfl, one_mul]
    rfl
  · intro b _ hb
    rw [permOp_apply, if_neg (Ne.symm hb), zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma permOp_one : permOp (1 : Equiv.Perm V) = 1 := by
  ext i j
  rw [permOp_apply, Matrix.one_apply]
  rfl

lemma permOp_inv_mul (σ : Equiv.Perm V) : permOp σ⁻¹ * permOp σ = 1 := by
  rw [← permOp_mul, inv_mul_cancel, permOp_one]

lemma permOp_mul_inv (σ : Equiv.Perm V) : permOp σ * permOp σ⁻¹ = 1 := by
  rw [← permOp_mul, mul_inv_cancel, permOp_one]

lemma conj_apply (σ : Equiv.Perm V) (A : Op V) (i j : V → Fin 2) :
    (permOp σ * A * permOp σ⁻¹) i j = A (fun v => i (σ v)) (fun v => j (σ v)) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (fun v => j (σ v))]
  · have h1 : (fun v => (fun v => j (σ v)) (σ⁻¹ v)) = j := by funext v; simp
    rw [permOp_apply, if_pos h1, mul_one, Matrix.mul_apply, Finset.sum_eq_single (fun v => i (σ v))]
    · rw [permOp_apply, if_pos rfl, one_mul]
    · intro b _ hb; rw [permOp_apply, if_neg (Ne.symm hb), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    rw [permOp_apply, if_neg, mul_zero]
    intro h
    apply hb
    funext v
    have := congrFun h (σ v)
    simpa using this
  · intro h; exact absurd (Finset.mem_univ _) h

lemma conj_tensorOp (σ : Equiv.Perm V) (A : V → Matrix (Fin 2) (Fin 2) ℂ) :
    permOp σ * tensorOp A * permOp σ⁻¹ = tensorOp (fun w => A (σ⁻¹ w)) := by
  ext i j
  rw [conj_apply]
  simp only [tensorOp, Matrix.of_apply]
  rw [← Equiv.prod_comp σ (fun w => A (σ⁻¹ w) (i w) (j w))]
  simp

lemma conj_onQubit (σ : Equiv.Perm V) (q : V) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    permOp σ * onQubit q M * permOp σ⁻¹ = onQubit (σ q) M := by
  unfold onQubit
  rw [conj_tensorOp]
  congr 1
  funext w
  by_cases h : w = σ q
  · subst h; simp
  · rw [Function.update_of_ne h, Function.update_of_ne]
    intro h'; apply h; rw [← h']; simp

lemma conj_onPair (σ : Equiv.Perm V) (a b : V) (U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    permOp σ * onPair a b U * permOp σ⁻¹ = onPair (σ a) (σ b) U := by
  ext i j
  rw [conj_apply, onPair_apply, onPair_apply]
  congr 1
  apply propext
  constructor
  · intro h w h1 h2
    have := h (σ⁻¹ w) (by intro e; apply h1; rw [← e]; simp) (by intro e; apply h2; rw [← e]; simp)
    simpa using this
  · intro h v h1 h2
    exact h (σ v) (fun e => h1 (σ.injective e)) (fun e => h2 (σ.injective e))

lemma onPair_swap (a b : V) (hab : a ≠ b) : onPair a b matSWAP = permOp (Equiv.swap a b) := by
  ext i j
  rw [onPair_apply]
  simp only [permOp, Matrix.of_apply, matSWAP]
  by_cases h : ∀ v, v ≠ a → v ≠ b → i v = j v
  · rw [if_pos h]
    by_cases h2 : i a = j b ∧ i b = j a
    · rw [if_pos h2, if_pos]
      funext v
      by_cases hva : v = a
      · subst hva; simp [Equiv.swap_apply_left, h2.2]
      · by_cases hvb : v = b
        · subst hvb; simp [Equiv.swap_apply_right, h2.1]
        · rw [Equiv.swap_apply_of_ne_of_ne hva hvb]; exact h v hva hvb
    · rw [if_neg h2, if_neg]
      intro e
      apply h2
      have e1 := congrFun e a
      have e2 := congrFun e b
      simp only [Equiv.swap_apply_left, Equiv.swap_apply_right] at e1 e2
      exact ⟨e2, e1⟩
  · rw [if_neg h, if_neg]
    intro e
    apply h
    intro v hva hvb
    have := congrFun e v
    simp only [Equiv.swap_apply_of_ne_of_ne hva hvb] at this
    exact this

lemma permOp_conjTranspose (σ : Equiv.Perm V) : (permOp σ)ᴴ = permOp σ⁻¹ := by
  ext i j
  rw [Matrix.conjTranspose_apply, permOp_apply, permOp_apply]
  by_cases h : (fun v => j (σ v)) = i
  · rw [if_pos h, if_pos]
    · simp
    · rw [← h]; funext v; simp
  · rw [if_neg h, if_neg]
    · simp
    · intro e; apply h; rw [← e]; funext v; simp

lemma conj_unitary (σ : Equiv.Perm V) (A : Op V) (hA : A ∈ Matrix.unitaryGroup (V → Fin 2) ℂ) :
    permOp σ * A * permOp σ⁻¹ ∈ Matrix.unitaryGroup (V → Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA ⊢
  rw [Matrix.star_eq_conjTranspose] at hA ⊢
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, permOp_conjTranspose, permOp_conjTranspose,
    inv_inv]
  calc permOp σ * A * permOp σ⁻¹ * (permOp σ * (Aᴴ * permOp σ⁻¹))
      = permOp σ * A * (permOp σ⁻¹ * permOp σ) * Aᴴ * permOp σ⁻¹ := by
        simp only [Matrix.mul_assoc]
    _ = 1 := by
        rw [permOp_inv_mul, Matrix.mul_one, Matrix.mul_assoc (permOp σ), hA, Matrix.mul_one,
          permOp_mul_inv]

lemma conj_supp (σ : Equiv.Perm V) (S : Finset V) (A : Op V) (hA : IsSupportedOn S A) :
    IsSupportedOn (S.map σ.toEmbedding) (permOp σ * A * permOp σ⁻¹) := by
  obtain ⟨B, hB⟩ := hA
  refine ⟨fun a b => B (fun v => a ⟨σ v.1, Finset.mem_map_of_mem _ v.2⟩)
    (fun v => b ⟨σ v.1, Finset.mem_map_of_mem _ v.2⟩), fun i j => ?_⟩
  rw [conj_apply, hB]
  have hiff : (∀ v, v ∉ S → i (σ v) = j (σ v)) ↔ (∀ w, w ∉ S.map σ.toEmbedding → i w = j w) := by
    constructor
    · intro h w hw
      have := h (σ⁻¹ w) (by
        intro hm; apply hw; rw [Finset.mem_map]; exact ⟨σ⁻¹ w, hm, by simp⟩)
      simpa using this
    · intro h v hv
      exact h (σ v) (by
        rw [Finset.mem_map]; rintro ⟨u, hu, e⟩
        simp only [Equiv.coe_toEmbedding] at e
        rw [σ.injective e] at hu; exact hv hu)
  by_cases h : ∀ v, v ∉ S → i (σ v) = j (σ v)
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

lemma conj_pauli (σ : Equiv.Perm V) (P : V → Pauli) :
    permOp σ * pauliOp P * permOp σ⁻¹ = pauliOp (fun w => P (σ⁻¹ w)) := by
  unfold pauliOp
  rw [conj_tensorOp]

/-! relabelled gates -/

noncomputable def relabel (σ : Equiv.Perm V) : Gate V → Gate V
  | Gate.idle q => Gate.idle (σ q)
  | Gate.prep q => Gate.prep (σ q)
  | Gate.meas q l => Gate.meas (σ q) l
  | Gate.u1 q U => Gate.u1 (σ q) U
  | Gate.u2 a b U => Gate.u2 (σ a) (σ b) U
  | Gate.ctrl S U => Gate.ctrl (S.map σ.toEmbedding) (fun x => permOp σ * U x * permOp σ⁻¹)

lemma relabel_support (σ : Equiv.Perm V) (g : Gate V) :
    (relabel σ g).support = g.support.map σ.toEmbedding := by
  cases g <;> simp [relabel, Gate.support, Finset.map_insert, Finset.map_singleton]

lemma up_relabel (σ : Equiv.Perm V) (x : Record) (g : Gate V) :
    Gate.unitaryPart x (relabel σ g) = permOp σ * Gate.unitaryPart x g * permOp σ⁻¹ := by
  cases g with
  | idle q => simp [relabel, Gate.unitaryPart, permOp_mul_inv]
  | prep q => simp [relabel, Gate.unitaryPart, permOp_mul_inv]
  | meas q l => simp [relabel, Gate.unitaryPart, permOp_mul_inv]
  | u1 q U => simp only [relabel, Gate.unitaryPart]; rw [conj_onQubit]
  | u2 a b U => simp only [relabel, Gate.unitaryPart]; rw [conj_onPair]
  | ctrl S U => rfl

lemma relabel_measLabel (σ : Equiv.Perm V) (g : Gate V) : (relabel σ g).measLabel? = g.measLabel? := by
  cases g <;> rfl

lemma relabel_pmiB (σ : Equiv.Perm V) (g : Gate V) : pmiB (relabel σ g) = pmiB g := by
  cases g <;> rfl

lemma prod_relabel (σ : Equiv.Perm V) (x : Record) (L : List (Gate V)) :
    ((L.map (relabel σ)).map (Gate.unitaryPart x)).prod =
      permOp σ * (L.map (Gate.unitaryPart x)).prod * permOp σ⁻¹ := by
  induction L with
  | nil => simp [permOp_mul_inv]
  | cons g L ih =>
    simp only [List.map_cons, List.prod_cons, ih, up_relabel]
    calc permOp σ * Gate.unitaryPart x g * permOp σ⁻¹ *
          (permOp σ * (L.map (Gate.unitaryPart x)).prod * permOp σ⁻¹)
        = permOp σ * Gate.unitaryPart x g * (permOp σ⁻¹ * permOp σ) *
          (L.map (Gate.unitaryPart x)).prod * permOp σ⁻¹ := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [permOp_inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]

lemma relabel_partition (σ : Equiv.Perm V) (L : List (Gate V)) (hL : Circuit.IsPartitionLayer L) :
    Circuit.IsPartitionLayer (L.map (relabel σ)) := by
  refine ⟨?_, ?_⟩
  · rw [List.pairwise_map]
    refine List.Pairwise.imp ?_ hL.1
    intro a b hab
    rw [relabel_support, relabel_support, Finset.disjoint_map]
    exact hab
  · intro v
    obtain ⟨g, hg, hv⟩ := hL.2 (σ⁻¹ v)
    refine ⟨relabel σ g, List.mem_map_of_mem hg, ?_⟩
    rw [relabel_support, Finset.mem_map]
    exact ⟨σ⁻¹ v, hv, by simp⟩

/-! SWAP -/

lemma swap_conj_apply (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (i j : Fin 2 × Fin 2) :
    (matSWAP * M * matSWAPᴴ) i j = M i.swap j.swap := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j.swap]
  · rw [Matrix.conjTranspose_apply]
    simp only [matSWAP, Matrix.of_apply, Prod.fst_swap, Prod.snd_swap, and_self, if_true, star_one,
      mul_one]
    rw [Matrix.mul_apply, Finset.sum_eq_single i.swap]
    · simp
    · intro b _ hb
      simp only [Matrix.of_apply]
      rw [if_neg, zero_mul]
      rintro ⟨h1, h2⟩; apply hb; ext <;> simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    rw [Matrix.conjTranspose_apply]
    simp only [matSWAP, Matrix.of_apply]
    rw [if_neg, star_zero, mul_zero]
    rintro ⟨h1, h2⟩; apply hb; ext <;> simp [h1, h2]
  · intro h; exact absurd (Finset.mem_univ _) h

lemma swap_unitary : matSWAP ∈ Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have := swap_conj_apply (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
  ext i j
  have h := this i j
  rw [Matrix.mul_one] at h
  rw [h]
  simp only [Matrix.one_apply]
  by_cases e : i = j
  · subst e; simp
  · rw [if_neg, if_neg e]
    intro e'; apply e
    have := congrArg Prod.swap e'
    simpa using this

lemma swap_clifford : IsClifford2 matSWAP := by
  refine ⟨swap_unitary, fun P Q => ⟨Q, P, 1, ?_⟩⟩
  ext i j
  rw [swap_conj_apply, one_smul]
  simp only [Matrix.kroneckerMap_apply, Prod.fst_swap, Prod.snd_swap]
  ring

/-! layers of SWAP gates -/

def ValidM (G : SimpleGraph V) (M : List (V × V)) : Prop :=
  (∀ e ∈ M, G.Adj e.1 e.2) ∧ M.Pairwise (fun e f => e.1 ≠ f.1 ∧ e.1 ≠ f.2 ∧ e.2 ≠ f.1 ∧ e.2 ≠ f.2)

noncomputable def swL (M : List (V × V)) : List (Gate V) :=
  M.map (fun e => Gate.u2 e.1 e.2 matSWAP) ++
    (Finset.univ.filter (fun v => ∀ e ∈ M, v ≠ e.1 ∧ v ≠ e.2)).toList.map Gate.idle

lemma mem_swL (M : List (V × V)) (g : Gate V) :
    g ∈ swL M ↔ (∃ e ∈ M, g = Gate.u2 e.1 e.2 matSWAP) ∨
      (∃ q, (∀ e ∈ M, q ≠ e.1 ∧ q ≠ e.2) ∧ g = Gate.idle q) := by
  unfold swL
  simp only [List.mem_append, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro (⟨e, he, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl ⟨e, he, rfl⟩
    · exact Or.inr ⟨q, hq, rfl⟩
  · rintro (⟨e, he, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact Or.inl ⟨e, he, rfl⟩
    · exact Or.inr ⟨q, hq, rfl⟩

lemma swL_partition (G : SimpleGraph V) (M : List (V × V)) (hM : ValidM G M) :
    Circuit.IsPartitionLayer (swL M) := by
  classical
  refine ⟨?_, ?_⟩
  · unfold swL
    rw [List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ hM.2
      intro e f h
      simp only [Gate.support]
      rw [Finset.disjoint_left]
      intro v hv hv'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv hv'
      rcases hv with rfl | rfl <;> rcases hv' with h1 | h1
      · exact h.1 h1
      · exact h.2.1 h1
      · exact h.2.2.1 h1
      · exact h.2.2.2 h1
    · rw [List.pairwise_map]
      refine List.Pairwise.imp ?_ (Finset.nodup_toList _)
      intro a b hab
      simp [Gate.support, hab]
    · intro a ha b hb
      obtain ⟨e, he, rfl⟩ := List.mem_map.mp ha
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
      simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Gate.support, Finset.disjoint_singleton_right, Finset.mem_insert,
        Finset.mem_singleton, not_or]
      exact ⟨fun h => (hq e he).1 h, fun h => (hq e he).2 h⟩
  · intro v
    by_cases h : ∀ e ∈ M, v ≠ e.1 ∧ v ≠ e.2
    · exact ⟨Gate.idle v, (mem_swL M _).mpr (Or.inr ⟨v, h, rfl⟩), by simp [Gate.support]⟩
    · push_neg at h
      obtain ⟨e, he, hv⟩ := h
      refine ⟨Gate.u2 e.1 e.2 matSWAP, (mem_swL M _).mpr (Or.inl ⟨e, he, rfl⟩), ?_⟩
      simp only [Gate.support, Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : v = e.1
      · exact Or.inl h1
      · exact Or.inr (hv h1)

lemma swL_prod (G : SimpleGraph V) (M : List (V × V)) (hM : ValidM G M) (x : Record) :
    ((swL M).map (Gate.unitaryPart x)).prod = permOp ((M.map (fun e => Equiv.swap e.1 e.2)).prod) := by
  unfold swL
  rw [List.map_append, List.prod_append]
  have h2 : (((Finset.univ.filter (fun v => ∀ e ∈ M, v ≠ e.1 ∧ v ≠ e.2)).toList.map Gate.idle).map
      (Gate.unitaryPart x)).prod = 1 := by
    apply List.prod_eq_one
    intro a ha
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hg
    rfl
  rw [h2, Matrix.mul_one]
  have hadj := hM.1
  clear hM h2
  induction M with
  | nil => simp [permOp_one]
  | cons e M ih =>
    simp only [List.map_cons, List.prod_cons, Gate.unitaryPart]
    rw [ih (fun f hf => hadj f (List.mem_cons_of_mem _ hf)), permOp_mul,
      onPair_swap e.1 e.2 (G.ne_of_adj (hadj e List.mem_cons_self))]

lemma validM_reverse (G : SimpleGraph V) (M : List (V × V)) (hM : ValidM G M) : ValidM G M.reverse := by
  refine ⟨fun e he => hM.1 e (List.mem_reverse.mp he), ?_⟩
  rw [List.pairwise_reverse]
  refine List.Pairwise.imp ?_ hM.2
  intro a b h
  exact ⟨Ne.symm h.1, Ne.symm h.2.2.1, Ne.symm h.2.1, Ne.symm h.2.2.2⟩

lemma swaps_rev (M : List (V × V)) :
    (M.reverse.map (fun e => Equiv.swap e.1 e.2)).prod = ((M.map (fun e => Equiv.swap e.1 e.2)).prod)⁻¹ := by
  rw [List.prod_inv_reverse, List.map_map, List.map_reverse]
  congr 2

noncomputable def sig (M : List (V × V)) : Equiv.Perm V := (M.map (fun e => Equiv.swap e.1 e.2)).prod

lemma fwd_prod (G : SimpleGraph V) (Ls : List (List (V × V))) (hLs : ∀ M ∈ Ls, ValidM G M) (x : Record) :
    ((Ls.reverse.map swL).map (fun L => (L.map (Gate.unitaryPart x)).prod)).reverse.prod =
      permOp ((Ls.map sig).prod) := by
  rw [List.map_map, List.map_reverse, List.reverse_reverse]
  induction Ls with
  | nil => simp [permOp_one]
  | cons M Ls ih =>
    simp only [List.map_cons, List.prod_cons, Function.comp]
    rw [swL_prod G M (hLs M List.mem_cons_self) x, permOp_mul]
    rw [ih (fun M' hM' => hLs M' (List.mem_cons_of_mem _ hM'))]
    rfl

lemma bwd_prod (G : SimpleGraph V) (Ls : List (List (V × V))) (hLs : ∀ M ∈ Ls, ValidM G M) (x : Record) :
    ((Ls.map (fun M => swL M.reverse)).map (fun L => (L.map (Gate.unitaryPart x)).prod)).reverse.prod =
      permOp ((Ls.map sig).prod)⁻¹ := by
  rw [List.prod_inv_reverse, List.map_map]
  induction Ls with
  | nil => simp [permOp_one]
  | cons M Ls ih =>
    simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      Matrix.mul_one, mul_one, Function.comp]
    rw [ih (fun M' hM' => hLs M' (List.mem_cons_of_mem _ hM')), permOp_mul,
      swL_prod G M.reverse (validM_reverse G M (hLs M List.mem_cons_self)) x, swaps_rev]
    rfl

lemma restrict_refl (Φ : Op V → Op V) : restrictChannel (Function.Embedding.refl V) Φ = Φ := by
  funext ρ
  simp only [restrictChannel]
  have hemb : embedState (Function.Embedding.refl V) ρ = ρ := by
    ext i j
    simp only [embedState, Matrix.of_apply, Function.Embedding.refl_apply]
    rw [if_pos]
    intro v hv
    exact absurd rfl (hv v)
  rw [hemb]
  ext a b
  simp only [ptraceTo, Matrix.of_apply, Function.Embedding.refl_apply]
  rw [Finset.sum_eq_single a]
  · rw [Finset.sum_eq_single b]
    · rw [if_pos ⟨rfl, rfl, fun v hv => absurd rfl (hv v)⟩]
    · intro j _ hj
      rw [if_neg]
      rintro ⟨_, h2, _⟩
      exact hj (funext fun w => congrFun h2 w)
    · simp
  · intro i _ hi
    refine Finset.sum_eq_zero (fun j _ => ?_)
    rw [if_neg]
    rintro ⟨h1, _, _⟩
    exact hi (funext fun w => congrFun h1 w)
  · simp


/-! the relation ≳ -/

lemma ls_mono {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω) {D : ℕ} (F : Ω → Fault D V)
    (p q : ℝ) (hp : 0 ≤ p) (hpq : p ≤ q) (h : IsLocalStochastic μ F p) : IsLocalStochastic μ F q :=
  ⟨h.1, fun W => (h.2 W).trans (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hp hpq _))⟩

lemma ls_one {Ω : Type} [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω)
    [MeasureTheory.IsProbabilityMeasure μ] {D : ℕ} (F : Ω → Fault D V) (hF : Measurable F) :
    IsLocalStochastic μ F 1 :=
  ⟨hF, fun W => by simp [MeasureTheory.prob_le_one]⟩

lemma gtrsim_mono (Λ Λ' lam : ℝ) (A B : Circuit V) (h : Gtrsim Λ lam A B) (hΛ : Λ ≤ Λ') :
    Gtrsim Λ' lam A B := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨lt_of_lt_of_le h0 hΛ, h1, fun Ω _ μ _ p hp0 hp1 F' hF' => ?_⟩
  obtain ⟨F, hF, hch⟩ := h2 Ω μ p hp0 hp1 F' hF'
  refine ⟨F, ls_mono μ F _ _ (by positivity) ?_ hF, hch⟩
  exact mul_le_mul_of_nonneg_right hΛ (Real.rpow_nonneg hp0 _)

lemma gtrsim_mono_lam (Λ lam lam' : ℝ) (A B : Circuit V) (h : Gtrsim Λ lam A B) (hl : lam' ≤ lam)
    (hl' : 0 < lam') : Gtrsim Λ lam' A B := by
  obtain ⟨h0, h1, h2⟩ := h
  refine ⟨h0, hl', fun Ω _ μ _ p hp0 hp1 F' hF' => ?_⟩
  obtain ⟨F, hF, hch⟩ := h2 Ω μ p hp0 hp1 F' hF'
  refine ⟨F, ls_mono μ F _ _ (by positivity) ?_ hF, hch⟩
  apply mul_le_mul_of_nonneg_left _ h0.le
  rcases eq_or_lt_of_le hp0 with h | h
  · subst h; rw [Real.zero_rpow h1.ne', Real.zero_rpow hl'.ne']
  · exact Real.rpow_le_rpow_of_exponent_ge h hp1 hl

lemma gtrsim_trans (A B Cc : Circuit V) (Λ₁ l₁ Λ₂ l₂ : ℝ) (h1 : Gtrsim Λ₁ l₁ B A)
    (h2 : Gtrsim Λ₂ l₂ Cc B) (hΛ₁ : 1 ≤ Λ₁) : Gtrsim (Λ₁ * Λ₂ ^ l₁) (l₁ * l₂) Cc A := by
  obtain ⟨a0, a1, a2⟩ := h1
  obtain ⟨b0, b1, b2⟩ := h2
  refine ⟨by positivity, by positivity, fun Ω _ μ _ p hp0 hp1 F hF => ?_⟩
  obtain ⟨FB, hFB, hchB⟩ := b2 Ω μ p hp0 hp1 F hF
  have hq0 : 0 ≤ Λ₂ * p ^ l₂ := by positivity
  by_cases hq : Λ₂ * p ^ l₂ ≤ 1
  · obtain ⟨FA, hFA, hchA⟩ := a2 Ω μ _ hq0 hq FB hFB
    have e : Λ₁ * (Λ₂ * p ^ l₂) ^ l₁ = Λ₁ * Λ₂ ^ l₁ * p ^ (l₁ * l₂) := by
      rw [Real.mul_rpow b0.le (Real.rpow_nonneg hp0 _), ← Real.rpow_mul hp0, mul_comm l₂ l₁]; ring
    rw [e] at hFA
    refine ⟨FA, hFA, fun ω => ?_⟩
    rw [hchA ω, restrict_refl, hchB ω]
  · push_neg at hq
    obtain ⟨FA, hFA, hchA⟩ := a2 Ω μ 1 zero_le_one le_rfl FB (ls_one μ FB hFB.1)
    refine ⟨FA, ls_mono μ FA _ _ (by positivity) ?_ hFA, fun ω => ?_⟩
    · rw [Real.one_rpow, mul_one]
      have : 1 ≤ (Λ₂ * p ^ l₂) ^ l₁ := Real.one_le_rpow hq.le a1.le
      rw [Real.mul_rpow b0.le (Real.rpow_nonneg hp0 _), ← Real.rpow_mul hp0] at this
      calc Λ₁ = Λ₁ * 1 := (mul_one _).symm
        _ ≤ Λ₁ * (Λ₂ ^ l₁ * p ^ (l₂ * l₁)) := mul_le_mul_of_nonneg_left this (by linarith)
        _ = Λ₁ * Λ₂ ^ l₁ * p ^ (l₁ * l₂) := by rw [mul_comm l₂ l₁]; ring
    · rw [hchA ω, restrict_refl, hchB ω]

lemma sub_symm (Δ : ℕ) (A B : Circuit V) (h : IsSubstitutionMove Δ A B) : IsSubstitutionMove Δ B A := by
  obtain ⟨hd, m, R, hdisj, hR, hreg, hgate⟩ := h
  exact ⟨hd.symm, m, R, hdisj, fun j => ⟨(hR j).2.1, (hR j).1, (hR j).2.2⟩,
    fun j x ρ => (hreg j x ρ).symm, fun s v h => (hgate s v h).symm⟩

/-! the inflated circuit simulates the original one -/

lemma range_mul_map {α : Type*} (a D : ℕ) (g : ℕ → α) :
    (List.range (a * D)).map g =
      (List.range D).flatMap (fun t => (List.range a).map (fun i => g (a * t + i))) := by
  induction D with
  | zero => simp
  | succ D ih =>
    rw [show a * (D + 1) = a * D + a by ring, List.range_add, List.map_append, ih, List.range_succ,
      List.flatMap_append]
    simp [List.map_map, Function.comp]

lemma layerKraus_idle (r : Record) (y : V → Fin 2) : layerKraus (idleLayer V) r y = 1 := by
  unfold layerKraus
  apply List.prod_eq_one
  intro a ha
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
  obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
  rfl

lemma idx_div (a m q r : ℕ) (hr : r < a + m) : ((a + m) * q + r) / (a + m) = q := by
  rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add]

lemma idx_mod (a m q r : ℕ) (hr : r < a + m) : ((a + m) * q + r) % (a + m) = r := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]

lemma rev_PP (A X : Circuit V) (a m D : ℕ) (fX fA : ℕ → V → Pauli) (r : Record)
    (yyX yyA : ℕ → V → Fin 2)
    (hlay : ∀ n i, n < D → i < a + m →
      X.layerAt ((a + m) * n + i) = if i < a then A.layerAt (a * n + i) else idleLayer V)
    (hf1 : ∀ n i, n < D → i < a → fX ((a + m) * n + i) = fA (a * n + i))
    (hf2 : ∀ n i, n < D → a ≤ i → i < a + m → fX ((a + m) * n + i) = fun _ => Pauli.I)
    (hy1 : ∀ n i, n < D → i < a → yyX ((a + m) * n + i) = yyA (a * n + i)) :
    ∀ n, n ≤ D → PP X fX r yyX ((a + m) * n) = PP A fA r yyA (a * n) := by
  intro n
  induction n with
  | zero => intro _; simp [PP_zero]
  | succ n ih =>
    intro hn
    have hnD : n < D := by omega
    rw [show (a + m) * (n + 1) = (a + m) * n + (a + m) by ring,
      show a * (n + 1) = a * n + a by ring, PP_add, PP_add, ih (by omega)]
    refine congrArg (· * PP A fA r yyA (a * n)) ?_
    rw [List.range_add, List.map_append, List.reverse_append, List.prod_append, List.map_map]
    have hone : ((List.range m).map ((fun i => pauliOp (fX ((a + m) * n + i)) *
        layerKraus (X.layerAt ((a + m) * n + i)) r (yyX ((a + m) * n + i))) ∘
        (fun j => a + j))).reverse.prod = 1 := by
      apply List.prod_eq_one
      intro w hw
      rw [List.mem_reverse] at hw
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hw
      have hj' : j < m := List.mem_range.mp hj
      simp only [Function.comp]
      rw [hf2 n (a + j) hnD (by omega) (by omega), pauliOp_I, Matrix.one_mul,
        hlay n (a + j) hnD (by omega), if_neg (by omega), layerKraus_idle]
    rw [hone, Matrix.one_mul]
    refine congrArg (fun l => (List.reverse l).prod) ?_
    apply List.map_congr_left
    intro i hi
    have hi' : i < a := List.mem_range.mp hi
    rw [hf1 n i hnD hi', hy1 n i hnD hi', hlay n i hnD (by omega), if_pos hi']

set_option maxHeartbeats 1000000 in
theorem rev_chan (A X : Circuit V) (a m D : ℕ) (ha : 1 ≤ a) (hAD : A.depth = a * D)
    (f : ℕ → List (List (Gate V))) (hX : X = mkC D f) (hflen : ∀ t, (f t).length = a + m)
    (hf : ∀ t, t < D → f t =
      (List.range a).map (fun i => A.layerAt (a * t + i)) ++ List.replicate m (idleLayer V))
    (F : Fault A.depth V) (FX : Fault X.depth V)
    (hFX1 : ∀ (s : Fin X.depth) (v : V) (hb : a * ((s : ℕ) / (a + m)) + (s : ℕ) % (a + m) < A.depth),
      (s : ℕ) % (a + m) < a → FX s v = F ⟨_, hb⟩ v)
    (hFX2 : ∀ (s : Fin X.depth) (v : V), ¬ (s : ℕ) % (a + m) < a → FX s v = Pauli.I) :
    X.noisyChannel FX = A.noisyChannel F := by
  classical
  have hdX : X.depth = (a + m) * D := by rw [hX]; exact mkC_depth D (a + m) f hflen
  have hget : ∀ t, t < D → ∀ i, i < a + m →
      (f t).getD i [] = if i < a then A.layerAt (a * t + i) else idleLayer V := by
    intro t ht i hi
    rw [hf t ht]
    split_ifs with h
    · rw [List.getD_append _ _ _ _ (by simp; exact h), List.getD_eq_getElem _ _ (by simp; exact h)]
      simp
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp
  have hlay : ∀ q i, q < D → i < a + m →
      X.layerAt ((a + m) * q + i) = if i < a then A.layerAt (a * q + i) else idleLayer V := by
    intro q i hq hi
    rw [hX, mkC_layerAt D (a + m) f hflen q i hq hi, hget q hq i hi]
  have hqD : ∀ s : ℕ, s < X.depth → s / (a + m) < D := by
    intro s hs; rw [hdX] at hs; exact Nat.div_lt_of_lt_mul hs
  have hsdec : ∀ s : ℕ, s = (a + m) * (s / (a + m)) + s % (a + m) := fun s => (Nat.div_add_mod s _).symm
  have hbnd : ∀ s : ℕ, s < X.depth → s % (a + m) < a → a * (s / (a + m)) + s % (a + m) < A.depth := by
    intro s hs hr
    rw [hAD]
    have h1 := hqD s hs
    have h2 : a * (s / (a + m) + 1) ≤ a * D := Nat.mul_le_mul_left a h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  have hlay' : ∀ s : ℕ, s < X.depth → X.layerAt s =
      if s % (a + m) < a then A.layerAt (a * (s / (a + m)) + s % (a + m)) else idleLayer V := by
    intro s hs
    conv_lhs => rw [hsdec s]
    exact hlay _ _ (hqD s hs) (Nat.mod_lt _ (by omega))
  have hιb : ∀ t : Fin A.depth, (a + m) * ((t : ℕ) / a) + (t : ℕ) % a < X.depth := by
    intro t
    have h1 : (t : ℕ) / a < D := by
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.2 hAD)
    have h2 : (a + m) * ((t : ℕ) / a + 1) ≤ (a + m) * D := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add, Nat.mul_one, ← hdX] at h2
    have := Nat.mod_lt (t : ℕ) (show 0 < a by omega)
    omega
  have hmodlt : ∀ t : ℕ, t % a < a + m := fun t => by have := Nat.mod_lt t (show 0 < a by omega); omega
  have hιmod : ∀ t : ℕ, ((a + m) * (t / a) + t % a) % (a + m) = t % a :=
    fun t => idx_mod a m _ _ (hmodlt t)
  have hιdiv : ∀ t : ℕ, ((a + m) * (t / a) + t % a) / (a + m) = t / a :=
    fun t => idx_div a m _ _ (hmodlt t)
  have hidx : ∀ t : ℕ, a * (((a + m) * (t / a) + t % a) / (a + m)) + ((a + m) * (t / a) + t % a) % (a + m) = t := by
    intro t; rw [hιdiv, hιmod, Nat.div_add_mod]
  -- measurement labels
  have hML : X.measLabels = A.measLabels := by
    unfold Circuit.measLabels
    congr 1
    simp only [Circuit.measLabelList, hX, mkC]
    rw [flatten_flatMap', filterMap_flatMap', layers_eq' A, hAD, range_mul_map, flatten_flatMap',
      filterMap_flatMap']
    apply List.flatMap_congr
    intro t ht
    rw [hf t (List.mem_range.mp ht), List.flatten_append, List.filterMap_append]
    have : (List.replicate m (idleLayer V)).flatten.filterMap Gate.measLabel? = [] := by
      induction m with
      | zero => rfl
      | succ j ih => simp [List.replicate_succ, List.flatten_cons, List.filterMap_append, lab_idle, ih]
    rw [this, List.append_nil]
  let Φ : (A.measLabels → Fin 2) → (X.measLabels → Fin 2) :=
    fun z l' => z ⟨l'.1, by rw [← hML]; exact l'.2⟩
  have hΦ : Function.Bijective Φ := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · intro z z' h
      funext l
      have := congrFun h ⟨l.1, by rw [hML]; exact l.2⟩
      exact this
    · simp only [Fintype.card_fun, Fintype.card_coe, hML]
  have hext : ∀ z, X.extLabels (Φ z) = A.extLabels z := by
    intro z
    funext l
    simp only [Circuit.extLabels]
    by_cases hl : l ∈ A.measLabels
    · have hl' : l ∈ X.measLabels := by rw [hML]; exact hl
      rw [dif_pos hl, dif_pos hl']
    · have hl' : l ∉ X.measLabels := by rw [hML]; exact hl
      rw [dif_neg hl, dif_neg hl']
  -- reset bits
  let e : (Fin A.depth → V → Fin 2) → (Fin X.depth → V → Fin 2) := fun y s v =>
    if h : (s : ℕ) % (a + m) < a then y ⟨a * ((s : ℕ) / (a + m)) + (s : ℕ) % (a + m), hbnd s s.2 h⟩ v
    else 0
  have he_at : ∀ y (t : Fin A.depth) v, e y ⟨_, hιb t⟩ v = y t v := by
    intro y t v
    simp only [e]
    rw [dif_pos (by rw [hιmod]; exact Nat.mod_lt _ (by omega))]
    congr 1
    exact Fin.ext (hidx t)
  have he_inj : Function.Injective e := by
    intro y1 y2 h
    funext t v
    rw [← he_at y1 t v, ← he_at y2 t v, h]
  have hprepX : ∀ (s : Fin X.depth) v, X.IsPrepAt s v → (s : ℕ) % (a + m) < a ∧
      A.IsPrepAt (a * ((s : ℕ) / (a + m)) + (s : ℕ) % (a + m)) v := by
    intro s v hp
    unfold Circuit.IsPrepAt at hp ⊢
    rw [hlay' s s.2] at hp
    split_ifs at hp with h
    · exact ⟨h, hp⟩
    · obtain ⟨q, hq⟩ := (mem_idleLayer _).mp hp
      cases hq
  have hrange : ∀ y' : Fin X.depth → V → Fin 2, (∀ s v, y' s v ≠ 0 → X.IsPrepAt s v) →
      ∃ y, e y = y' := by
    intro y' hy'
    refine ⟨fun t v => y' ⟨_, hιb t⟩ v, ?_⟩
    funext s v
    simp only [e]
    split_ifs with hr
    · congr 1
      apply Fin.ext
      simp only
      rw [Nat.add_comm (a * _), Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hr, zero_add,
        Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
      exact Nat.div_add_mod _ _
    · by_contra hne
      exact hr (hprepX s v (hy' s v (Ne.symm hne))).1
  have hcons : ∀ y : Fin A.depth → V → Fin 2,
      (∀ s v, e y s v ≠ 0 → X.IsPrepAt s v) ↔ (∀ t v, y t v ≠ 0 → A.IsPrepAt t v) := by
    intro y
    constructor
    · intro h t v hne
      have hp := h ⟨_, hιb t⟩ v (by rw [he_at]; exact hne)
      have := (hprepX _ v hp).2
      simp only at this
      rw [hidx] at this
      exact this
    · intro h s v hne
      simp only [e] at hne
      split_ifs at hne with hr
      · have hp := h _ v hne
        unfold Circuit.IsPrepAt at hp ⊢
        rw [hlay' s s.2, if_pos hr]
        exact hp
      · exact absurd rfl hne
  funext ρ
  unfold Circuit.noisyChannel Circuit.noisyBranch
  rw [← hΦ.sum_comp]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  have hsum : ∀ G : (Fin X.depth → V → Fin 2) → Op V, (∀ y', G y' ≠ 0 → ∃ y, e y = y') →
      ∑ y', G y' = ∑ y, G (e y) := by
    intro G hG
    rw [← Finset.sum_image (fun a _ b _ h => he_inj h)]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro y' _ hy'
    by_contra hne
    obtain ⟨y, rfl⟩ := hG y' hne
    exact hy' (Finset.mem_image_of_mem e (Finset.mem_univ y))
  rw [hsum _ (by
    intro y' hy'
    split_ifs at hy' with hc
    · exact hrange y' hc
    · exact absurd rfl hy')]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  have hK : X.noisyKraus FX (X.extLabels (Φ z)) (e y) = A.noisyKraus F (A.extLabels z) y := by
    rw [noisyKraus_eq_PP, noisyKraus_eq_PP, hext]
    rw [congrArg (PP X _ (A.extLabels z) _) hdX, congrArg (PP A _ (A.extLabels z) _) hAD]
    have hltX : ∀ n i, n < D → i < a + m → (a + m) * n + i < X.depth := by
      intro n i hn hi
      rw [hdX]
      have := Nat.mul_le_mul_left (a + m) (show n + 1 ≤ D by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    have hltA : ∀ n i, n < D → i < a → a * n + i < A.depth := by
      intro n i hn hi
      rw [hAD]
      have := Nat.mul_le_mul_left a (show n + 1 ≤ D by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    refine rev_PP A X a m D _ _ (A.extLabels z) _ _ hlay ?_ ?_ ?_ D le_rfl
    · intro n i hn hi
      have hdiv : ((a + m) * n + i) / (a + m) = n := idx_div a m n i (by omega)
      have hmod : ((a + m) * n + i) % (a + m) = i := idx_mod a m n i (by omega)
      funext v
      simp only [Fault.at, dif_pos (hltX n i hn (by omega)), dif_pos (hltA n i hn hi)]
      rw [hFX1 ⟨_, hltX n i hn (by omega)⟩ v
        (by show a * (((a + m) * n + i) / (a + m)) + ((a + m) * n + i) % (a + m) < A.depth
            rw [hdiv, hmod]; exact hltA n i hn hi)
        (by show ((a + m) * n + i) % (a + m) < a
            rw [hmod]; exact hi)]
      congr 1
      apply Fin.ext
      simp only
      rw [hdiv, hmod]
    · intro n i hn hi1 hi2
      funext v
      simp only [Fault.at, dif_pos (hltX n i hn hi2)]
      apply hFX2
      simp only
      rw [idx_mod a m n i hi2]
      omega
    · intro n i hn hi
      have hdiv : ((a + m) * n + i) / (a + m) = n := idx_div a m n i (by omega)
      have hmod : ((a + m) * n + i) % (a + m) = i := idx_mod a m n i (by omega)
      funext v
      rw [dif_pos (hltX n i hn (by omega)), dif_pos (hltA n i hn hi)]
      simp only [e]
      rw [dif_pos (by show ((a + m) * n + i) % (a + m) < a
                      rw [hmod]; exact hi)]
      congr 1
      apply Fin.ext
      simp only
      rw [hdiv, hmod]
  rw [hK]
  by_cases hc : ∀ t v, y t v ≠ 0 → A.IsPrepAt t v
  · rw [if_pos ((hcons y).mpr hc), if_pos hc]
  · rw [if_neg (fun h => hc ((hcons y).mp h)), if_neg hc]

set_option maxHeartbeats 1000000 in
theorem rev_infl (A : Circuit V) (a m D : ℕ) (ha : 1 ≤ a) (hAD : A.depth = a * D)
    (f : ℕ → List (List (Gate V))) (hflen : ∀ t, (f t).length = a + m)
    (hf : ∀ t, t < D → f t =
      (List.range a).map (fun i => A.layerAt (a * t + i)) ++ List.replicate m (idleLayer V)) :
    Gtrsim 1 1 A (mkC D f) := by
  classical
  set X := mkC D f with hX
  have hdX : X.depth = (a + m) * D := mkC_depth D (a + m) f hflen
  have hget : ∀ t, t < D → ∀ i, i < a + m →
      (f t).getD i [] = if i < a then A.layerAt (a * t + i) else idleLayer V := by
    intro t ht i hi
    rw [hf t ht]
    split_ifs with h
    · rw [List.getD_append _ _ _ _ (by simp; exact h), List.getD_eq_getElem _ _ (by simp; exact h)]
      simp
    · rw [List.getD_append_right _ _ _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp
  have hlay : ∀ q i, q < D → i < a + m →
      X.layerAt ((a + m) * q + i) = if i < a then A.layerAt (a * q + i) else idleLayer V := by
    intro q i hq hi
    rw [hX, mkC_layerAt D (a + m) f hflen q i hq hi, hget q hq i hi]
  have hqD : ∀ s : ℕ, s < X.depth → s / (a + m) < D := by
    intro s hs; rw [hdX] at hs; exact Nat.div_lt_of_lt_mul hs
  have hsdec : ∀ s : ℕ, s = (a + m) * (s / (a + m)) + s % (a + m) := fun s => (Nat.div_add_mod s _).symm
  have hbnd : ∀ s : ℕ, s < X.depth → s % (a + m) < a → a * (s / (a + m)) + s % (a + m) < A.depth := by
    intro s hs hr
    rw [hAD]
    have h1 := hqD s hs
    have h2 : a * (s / (a + m) + 1) ≤ a * D := Nat.mul_le_mul_left a h1
    rw [Nat.mul_add, Nat.mul_one] at h2
    omega
  have hlay' : ∀ s : ℕ, s < X.depth → X.layerAt s =
      if s % (a + m) < a then A.layerAt (a * (s / (a + m)) + s % (a + m)) else idleLayer V := by
    intro s hs
    conv_lhs => rw [hsdec s]
    exact hlay _ _ (hqD s hs) (Nat.mod_lt _ (by omega))
  refine ⟨one_pos, one_pos, fun Ω _ μ _ p hp0 hp1 F' hF' => ?_⟩
  let FX : Ω → Fault X.depth V := fun ω s v =>
    if h : (s : ℕ) % (a + m) < a then F' ω ⟨a * (s / (a + m)) + s % (a + m), hbnd s s.2 h⟩ v
    else Pauli.I
  -- the embedding of the wires
  have hιb : ∀ t : Fin A.depth, (a + m) * ((t : ℕ) / a) + (t : ℕ) % a < X.depth := by
    intro t
    have h1 : (t : ℕ) / a < D := by
      exact Nat.div_lt_of_lt_mul (lt_of_lt_of_eq t.2 hAD)
    have h2 : (a + m) * ((t : ℕ) / a + 1) ≤ (a + m) * D := Nat.mul_le_mul_left _ h1
    rw [Nat.mul_add, Nat.mul_one, ← hdX] at h2
    have := Nat.mod_lt (t : ℕ) (show 0 < a by omega)
    omega
  have hιmod : ∀ t : Fin A.depth, ((a + m) * ((t : ℕ) / a) + (t : ℕ) % a) % (a + m) = (t : ℕ) % a :=
    fun t => idx_mod a m _ _ (by have := Nat.mod_lt (t : ℕ) (show 0 < a by omega); omega)
  have hιdiv : ∀ t : Fin A.depth, ((a + m) * ((t : ℕ) / a) + (t : ℕ) % a) / (a + m) = (t : ℕ) / a :=
    fun t => idx_div a m _ _ (by have := Nat.mod_lt (t : ℕ) (show 0 < a by omega); omega)
  let ι : Fin A.depth × V ↪ Fin X.depth × V :=
    ⟨fun w => (⟨(a + m) * ((w.1 : ℕ) / a) + (w.1 : ℕ) % a, hιb w.1⟩, w.2), by
      intro w1 w2 h
      simp only [Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      have e1 := congrArg (· / (a + m)) h1
      have e2 := congrArg (· % (a + m)) h1
      rw [hιdiv, hιdiv] at e1
      rw [hιmod, hιmod] at e2
      refine Prod.ext (Fin.ext ?_) h2
      rw [← Nat.div_add_mod (w1.1 : ℕ) a, ← Nat.div_add_mod (w2.1 : ℕ) a, e1, e2]⟩
  have hFXι : ∀ ω (w : Fin A.depth × V), FX ω (ι w).1 (ι w).2 = F' ω w.1 w.2 := by
    intro ω w
    have hr : ((a + m) * ((w.1 : ℕ) / a) + (w.1 : ℕ) % a) % (a + m) < a := by
      rw [hιmod]; exact Nat.mod_lt _ (by omega)
    show (if h : ((a + m) * ((w.1 : ℕ) / a) + (w.1 : ℕ) % a) % (a + m) < a then
      F' ω ⟨a * (((a + m) * ((w.1 : ℕ) / a) + (w.1 : ℕ) % a) / (a + m)) +
        ((a + m) * ((w.1 : ℕ) / a) + (w.1 : ℕ) % a) % (a + m), hbnd _ (hιb w.1) h⟩ w.2
      else Pauli.I) = F' ω w.1 w.2
    rw [dif_pos hr]
    congr 1
    apply Fin.ext
    show a * (((a + m) * ((w.1 : ℕ) / a) + (w.1 : ℕ) % a) / (a + m)) +
        ((a + m) * ((w.1 : ℕ) / a) + (w.1 : ℕ) % a) % (a + m) = w.1
    rw [hιdiv, hιmod, Nat.div_add_mod]
  have hFXout : ∀ ω (w : Fin X.depth × V), (w.1 : ℕ) % (a + m) ≥ a → FX ω w.1 w.2 = Pauli.I := by
    intro ω w hw
    simp only [FX]
    split_ifs with h
    · exact absurd h (by omega)
    · rfl
  have hιsurj : ∀ w : Fin X.depth × V, (w.1 : ℕ) % (a + m) < a → ∃ w', ι w' = w := by
    intro w hw
    refine ⟨(⟨a * ((w.1 : ℕ) / (a + m)) + (w.1 : ℕ) % (a + m), hbnd _ w.1.2 hw⟩, w.2), ?_⟩
    refine Prod.ext (Fin.ext ?_) rfl
    show (a + m) * ((a * ((w.1 : ℕ) / (a + m)) + (w.1 : ℕ) % (a + m)) / a) +
      (a * ((w.1 : ℕ) / (a + m)) + (w.1 : ℕ) % (a + m)) % a = w.1
    rw [Nat.add_comm (a * _), Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt hw, zero_add,
      Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hw]
    exact (Nat.div_add_mod _ _)
  refine ⟨FX, ?_, fun ω => ?_⟩
  · rw [Real.rpow_one, one_mul]
    refine ⟨?_, ?_⟩
    · have hg : Measurable (fun (F0 : Fault A.depth V) (s : Fin X.depth) =>
          if h : (s : ℕ) % (a + m) < a then F0 ⟨a * (s / (a + m)) + s % (a + m), hbnd s s.2 h⟩
          else (fun _ => Pauli.I)) := by
        apply measurable_pi_lambda
        intro s
        split_ifs with h
        · exact measurable_pi_apply _
        · exact measurable_const
      have : FX = (fun (F0 : Fault A.depth V) (s : Fin X.depth) =>
          if h : (s : ℕ) % (a + m) < a then F0 ⟨a * (s / (a + m)) + s % (a + m), hbnd s s.2 h⟩
          else (fun _ => Pauli.I)) ∘ F' := by
        funext ω s v
        simp only [FX, Function.comp]
        split_ifs <;> rfl
      rw [this]
      exact hg.comp hF'.1
    · intro W
      by_cases hW : ∀ w ∈ W, (w.1 : ℕ) % (a + m) < a
      · let W' := W.preimage ι (ι.injective.injOn)
        have hset : {ω | W ⊆ (FX ω).supp} = {ω | W' ⊆ (F' ω).supp} := by
          ext ω
          simp only [Set.mem_setOf_eq, Fault.supp, Finset.subset_iff, Finset.mem_filter,
            Finset.mem_univ, true_and, W', Finset.mem_preimage]
          constructor
          · intro h w hw
            have := h hw
            rw [hFXι] at this
            exact this
          · intro h w hw
            obtain ⟨w', rfl⟩ := hιsurj w (hW w hw)
            rw [hFXι]
            exact h hw
        have hcard : W'.card = W.card := by
          simp only [W']
          rw [Finset.card_preimage]
          congr 1
          apply Finset.filter_true_of_mem
          intro w hw
          obtain ⟨w', hw'⟩ := hιsurj w (hW w hw)
          exact ⟨w', hw'⟩
        rw [hset, ← hcard]
        exact hF'.2 W'
      · push_neg at hW
        obtain ⟨w, hw, hr⟩ := hW
        have hempty : {ω | W ⊆ (FX ω).supp} = ∅ := by
          ext ω
          simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
          intro h
          have := h hw
          simp only [Fault.supp, Finset.mem_filter, Finset.mem_univ, true_and] at this
          exact this (hFXout ω w hr)
        rw [hempty]
        simp
  · rw [restrict_refl]
    refine rev_chan A X a m D ha hAD f hX hflen hf (F' ω) (FX ω) ?_ ?_
    · intro s v hb hr
      simp only [FX]
      rw [dif_pos hr]
    · intro s v hr
      simp only [FX]
      rw [dif_neg hr]

/-! well-formedness of the rerouted circuit -/

lemma relabel_gateWF (B X : Circuit V) (t s : ℕ) (σ : Equiv.Perm V) (g : Gate V) (hg : B.gateWF t g)
    (hl : ∀ l ∈ B.labelsBefore t, l ∈ X.labelsBefore s) : X.gateWF s (relabel σ g) := by
  cases g with
  | idle q => trivial
  | prep q => trivial
  | meas q l => trivial
  | u1 q U => exact hg
  | u2 a b U => exact ⟨fun h => hg.1 (σ.injective h), hg.2⟩
  | ctrl S U =>
    refine ⟨fun x => ⟨conj_unitary σ _ (hg.1 x).1, conj_supp σ S _ (hg.1 x).2⟩, fun x y hxy => ?_⟩
    show permOp σ * U x * permOp σ⁻¹ = permOp σ * U y * permOp σ⁻¹
    rw [hg.2 x y (fun l hl' => hxy l (hl l hl'))]

lemma relabel_cliff (σ : Equiv.Perm V) (g : Gate V) (hg : g.IsCliff) : (relabel σ g).IsCliff := by
  cases g with
  | idle q => trivial
  | prep q => trivial
  | meas q l => trivial
  | u1 q U => exact hg
  | u2 a b U => exact hg
  | ctrl S U =>
    intro x
    obtain ⟨P, hP, c, hc⟩ := hg x
    refine ⟨fun w => P (σ⁻¹ w), ?_, c, ?_⟩
    · intro w hw
      apply hP
      intro hmem
      apply hw
      rw [Finset.mem_map]
      exact ⟨σ⁻¹ w, hmem, by simp⟩
    · show permOp σ * U x * permOp σ⁻¹ = c • pauliOp (fun w => P (σ⁻¹ w))
      rw [hc, Matrix.mul_smul, Matrix.smul_mul, conj_pauli]

def Derived2 (G : SimpleGraph V) (B : Circuit V) (t : ℕ) (L' : List (Gate V)) : Prop :=
  L' = B.layerAt t ∨ L' = idleLayer V ∨ (∃ M, ValidM G M ∧ L' = swL M) ∨
    (∃ σ : Equiv.Perm V, L' = (B.layerAt t).map (relabel σ))

theorem mkC_wf2 (G : SimpleGraph V) (B : Circuit V) (hB : B.WellFormed) (m : ℕ) (hm : 0 < m)
    (f : ℕ → List (List (Gate V))) (hf : ∀ t, (f t).length = m)
    (hder : ∀ t < B.depth, ∀ L' ∈ f t, Derived2 G B t L')
    (hfirst : ∀ t < B.depth, ∀ q l, Gate.meas q l ∈ B.layerAt t → Gate.meas q l ∈ (f t).getD 0 [])
    (hlab : ∀ t < B.depth, ((f t).flatten).filterMap Gate.measLabel? =
      (B.layerAt t).filterMap Gate.measLabel?) :
    (mkC B.depth f).WellFormed := by
  refine ⟨?_, ?_⟩
  · intro s hs
    rw [mkC_depth B.depth m f hf] at hs
    have ht : s / m < B.depth := by
      rw [Nat.div_lt_iff_lt_mul hm]; rw [mul_comm]; exact hs
    have hi : s % m < m := Nat.mod_lt s hm
    rw [mkC_layerAt' B.depth m hm f hf s, if_pos ht]
    have hmem : (f (s / m)).getD (s % m) [] ∈ f (s / m) := by
      rw [List.getD_eq_getElem _ _ (by rw [hf]; exact hi)]
      exact List.getElem_mem _
    have hBt := hB.1 (s / m) ht
    have hlabels : ∀ l ∈ B.labelsBefore (s / m), l ∈ (mkC B.depth f).labelsBefore s := by
      intro l hl
      obtain ⟨s', q, hs', hq⟩ := (mem_labelsBefore B (s / m) l).mp hl
      rw [mem_labelsBefore]
      refine ⟨m * s', q, ?_, ?_⟩
      · have h1 : m * (s' + 1) ≤ m * (s / m) := Nat.mul_le_mul_left m hs'
        have h2 : m * (s / m) ≤ s := Nat.mul_div_le s m
        nlinarith
      · have := mkC_layerAt B.depth m f hf s' 0 (by omega) hm
        rw [Nat.add_zero] at this
        rw [this]
        exact hfirst s' (by omega) q l hq
    rcases hder (s / m) ht _ hmem with h | h | ⟨M, hM, h⟩ | ⟨σ, h⟩
    · rw [h]
      exact ⟨hBt.1, fun g hg => gateWF_transfer B _ (s / m) s g (hBt.2 g hg) hlabels⟩
    · rw [h]
      refine ⟨idleLayer_partition, fun g hg => ?_⟩
      obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
      trivial
    · rw [h]
      refine ⟨swL_partition G M hM, fun g hg => ?_⟩
      rcases (mem_swL M g).mp hg with ⟨e, he, rfl⟩ | ⟨q, _, rfl⟩
      · exact ⟨G.ne_of_adj (hM.1 e he), swap_unitary⟩
      · trivial
    · rw [h]
      refine ⟨relabel_partition σ _ hBt.1, fun g hg => ?_⟩
      obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
      exact relabel_gateWF B _ (s / m) s σ g0 (hBt.2 g0 hg0) hlabels
  · rw [mkC_measLabelList B f hlab]; exact hB.2

/-! the rerouting substitution -/

lemma unitary_of_empty (g : Gate V) (h : g.support ⊆ ∅) : g.IsUnitaryGate := by
  cases g <;> simp_all [Gate.support, Gate.IsUnitaryGate]

lemma relabel_unitary (σ : Equiv.Perm V) (g : Gate V) (h : g.IsUnitaryGate) :
    (relabel σ g).IsUnitaryGate := by
  cases g <;> simp_all [relabel, Gate.IsUnitaryGate]

lemma lp_idles (x : Record) (n : ℕ) :
    ((List.replicate n (idleLayer V)).map (fun L => (L.map (Gate.unitaryPart x)).prod)).reverse.prod = 1 := by
  apply List.prod_eq_one
  intro a ha
  rw [List.mem_reverse] at ha
  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp ha
  rw [List.eq_of_mem_replicate hL]
  apply List.prod_eq_one
  intro b hb
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hb
  obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
  rfl

lemma region_univ (X : Circuit V) (start n : ℕ) (W : List (List (Gate V))) (hW : W.length = n)
    (hlay : ∀ i, i < n → X.layerAt (start + i) = W.getD i []) (x : Record) :
    regionOp X ⟨Finset.univ, start, n⟩ x = (W.map (fun L => (L.map (Gate.unitaryPart x)).prod)).reverse.prod := by
  have e : (List.range n).map (fun i => (((X.layerAt (start + i)).filter fun g =>
      decide (g.support ⊆ Finset.univ)).map (Gate.unitaryPart x)).prod) =
      W.map (fun L => (L.map (Gate.unitaryPart x)).prod) := by
    apply List.ext_getElem
    · simp [hW]
    · intro i h1 h2
      simp only [List.getElem_map, List.getElem_range]
      rw [List.filter_eq_self.mpr (fun g _ => by simp), hlay i (by simpa using h1),
        List.getD_eq_getElem _ _ (by rw [hW]; simpa using h1)]
  unfold regionOp
  rw [e]

section Reroute
variable (G : SimpleGraph V) (B : Circuit V) (k Δ : ℕ) (hk : 0 < k)
  (perms : Fin k → Equiv.Perm V) (Ls : Fin k → List (List (V × V)))

def cIdx (s : ℕ) : Fin k := ⟨(s % (k + 1) - 1) % k, Nat.mod_lt _ hk⟩

noncomputable def f6 (s : ℕ) : List (List (Gate V)) := [B.layerAt s] ++ List.replicate (2 * Δ + 1) (idleLayer V)

noncomputable def win (α : Fin k) (s : ℕ) : List (List (Gate V)) :=
  (Ls α).reverse.map swL ++ [(B.layerAt s).map (relabel (perms α))] ++
    (Ls α).map (fun M => swL M.reverse) ++ List.replicate (2 * Δ - 2 * (Ls α).length) (idleLayer V)

noncomputable def f7 (s : ℕ) : List (List (Gate V)) :=
  if s % (k + 1) = 0 then f6 B Δ s else win B k Δ perms Ls (cIdx k hk s) s ++ [idleLayer V]

variable (hLs : ∀ α, (Ls α).length ≤ Δ ∧ (∀ M ∈ Ls α, ValidM G M) ∧ perms α = ((Ls α).map sig).prod)
include hLs

lemma win_len (α : Fin k) (s : ℕ) : (win B k Δ perms Ls α s).length = 2 * Δ + 1 := by
  have := (hLs α).1
  simp [win]; omega

lemma f7_len (s : ℕ) : (f7 B k Δ hk perms Ls s).length = 2 * Δ + 2 := by
  unfold f7
  split_ifs
  · simp [f6]
  · rw [List.length_append, win_len G B k Δ perms Ls hLs]; rfl

lemma win_prod (α : Fin k) (s : ℕ) (x : Record) :
    ((win B k Δ perms Ls α s).map (fun L => (L.map (Gate.unitaryPart x)).prod)).reverse.prod =
      ((B.layerAt s).map (Gate.unitaryPart x)).prod := by
  obtain ⟨_, hval, hπ⟩ := hLs α
  unfold win
  simp only [List.map_append, List.reverse_append, List.prod_append, List.map_cons, List.map_nil,
    List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil, Matrix.mul_one]
  rw [lp_idles, Matrix.one_mul, bwd_prod G _ hval, fwd_prod G _ hval, prod_relabel, ← hπ]
  calc permOp (perms α)⁻¹ * (permOp (perms α) * ((B.layerAt s).map (Gate.unitaryPart x)).prod *
        permOp (perms α)⁻¹ * permOp (perms α))
      = (permOp (perms α)⁻¹ * permOp (perms α)) * ((B.layerAt s).map (Gate.unitaryPart x)).prod *
        (permOp (perms α)⁻¹ * permOp (perms α)) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [permOp_inv_mul, Matrix.one_mul, Matrix.mul_one]

lemma f6_len (s : ℕ) : (f6 B Δ s).length = 2 * Δ + 2 := by simp [f6]

lemma mem_win (α : Fin k) (s : ℕ) (L : List (Gate V)) (hL : L ∈ win B k Δ perms Ls α s) :
    (∃ M, ValidM G M ∧ L = swL M) ∨ L = (B.layerAt s).map (relabel (perms α)) ∨ L = idleLayer V := by
  unfold win at hL
  simp only [List.mem_append, List.mem_map, List.mem_reverse, List.mem_singleton,
    List.mem_replicate] at hL
  rcases hL with ((⟨M, hM, rfl⟩ | rfl) | ⟨M, hM, rfl⟩) | ⟨_, rfl⟩
  · exact Or.inl ⟨M, (hLs α).2.1 M hM, rfl⟩
  · exact Or.inr (Or.inl rfl)
  · exact Or.inl ⟨M.reverse, validM_reverse G M ((hLs α).2.1 M hM), rfl⟩
  · exact Or.inr (Or.inr rfl)

theorem subR (hcolB : ∀ s, s < B.depth → s % (k + 1) ≠ 0 →
      ∀ g ∈ B.layerAt s, pmiB g = false ∨ ∃ q, g = Gate.idle q) :
    IsSubstitutionMove (2 * Δ + 1) (mkC B.depth (f6 B Δ)) (mkC B.depth (f7 B k Δ hk perms Ls)) := by
  classical
  set n := B.depth with hn
  have h6 := f6_len G B k Δ perms Ls hLs
  have h7 := f7_len G B k Δ hk perms Ls hLs
  have l6 : ∀ s i, s < n → i < 2 * Δ + 2 →
      (mkC n (f6 B Δ)).layerAt ((2 * Δ + 2) * s + i) = (f6 B Δ s).getD i [] :=
    fun s i hs hi => mkC_layerAt n (2 * Δ + 2) _ h6 s i hs hi
  have l7 : ∀ s i, s < n → i < 2 * Δ + 2 →
      (mkC n (f7 B k Δ hk perms Ls)).layerAt ((2 * Δ + 2) * s + i) = (f7 B k Δ hk perms Ls s).getD i [] :=
    fun s i hs hi => mkC_layerAt n (2 * Δ + 2) _ h7 s i hs hi
  have hcI : ∀ s : ℕ, s % (k + 1) ≠ 0 → ((cIdx k hk s : Fin k) : ℕ) = s % (k + 1) - 1 := by
    intro s hs
    simp only [cIdx]
    apply Nat.mod_eq_of_lt
    have := Nat.mod_lt s (show 0 < k + 1 by omega)
    omega
  have hwin6 : ∀ s i, i < 2 * Δ + 1 →
      (f6 B Δ s).getD i [] = ([B.layerAt s] ++ List.replicate (2 * Δ) (idleLayer V)).getD i [] := by
    intro s i hi
    rcases Nat.eq_zero_or_pos i with rfl | hpos
    · simp [f6]
    · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
      simp only [f6, List.singleton_append, List.getD_cons_succ]
      rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ (by simp; omega)]
      simp
  have hwin7 : ∀ s i, s % (k + 1) ≠ 0 → i < 2 * Δ + 1 →
      (f7 B k Δ hk perms Ls s).getD i [] = (win B k Δ perms Ls (cIdx k hk s) s).getD i [] := by
    intro s i hs hi
    simp only [f7, if_neg hs]
    rw [List.getD_append _ _ _ _ (by rw [win_len G B k Δ perms Ls hLs]; exact hi)]
  have hsep : ∀ s, (f6 B Δ s).getD (2 * Δ + 1) [] = (f7 B k Δ hk perms Ls s).getD (2 * Δ + 1) [] := by
    intro s
    unfold f7
    split_ifs
    · rfl
    · rw [List.getD_append_right _ _ _ _ (by rw [win_len G B k Δ perms Ls hLs]),
        win_len G B k Δ perms Ls hLs, Nat.sub_self]
      simp only [f6, List.singleton_append, List.getD_cons_succ, List.getD_cons_zero]
      rw [List.getD_eq_getElem _ _ (by simp)]
      simp
  let R : Fin n → Rect V := fun s =>
    ⟨if (s : ℕ) % (k + 1) = 0 then ∅ else Finset.univ, (2 * Δ + 2) * s, 2 * Δ + 1⟩
  have hdep6 : (mkC n (f6 B Δ)).depth = (2 * Δ + 2) * n := mkC_depth n _ _ h6
  have hdep7 : (mkC n (f7 B k Δ hk perms Ls)).depth = (2 * Δ + 2) * n := mkC_depth n _ _ h7
  have hwin_le : ∀ s : Fin n, (2 * Δ + 2) * (s : ℕ) + (2 * Δ + 1) ≤ (2 * Δ + 2) * n := by
    intro s
    have := Nat.mul_le_mul_left (2 * Δ + 2) (show (s : ℕ) + 1 ≤ n by omega)
    rw [Nat.mul_add, Nat.mul_one] at this
    omega
  refine ⟨by rw [hdep6, hdep7], n, R, ?_, ?_, ?_, ?_⟩
  · intro i j hij w v ⟨hi, hj⟩
    simp only [Rect.Mem, R] at hi hj
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
    · have := Nat.mul_le_mul_left (2 * Δ + 2) (show (i : ℕ) + 1 ≤ j by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
    · have := Nat.mul_le_mul_left (2 * Δ + 2) (show (j : ℕ) + 1 ≤ i by omega)
      rw [Nat.mul_add, Nat.mul_one] at this
      omega
  · intro s
    have hsn := s.2
    have hsplit : ∀ w, (2 * Δ + 2) * (s : ℕ) ≤ w → w < (2 * Δ + 2) * (s : ℕ) + (2 * Δ + 1) →
        ∃ i, i < 2 * Δ + 1 ∧ w = (2 * Δ + 2) * (s : ℕ) + i :=
      fun w h1 h2 => ⟨w - (2 * Δ + 2) * s, by omega, by omega⟩
    have hdich : ∀ (g : Gate V), g.support ⊆ (R s).Ω ∨ Disjoint g.support (R s).Ω := by
      intro g
      simp only [R]
      split_ifs
      · exact Or.inr (Finset.disjoint_empty_right _)
      · exact Or.inl (Finset.subset_univ _)
    refine ⟨⟨⟨by simp [R], ?_, fun w _ _ g _ => hdich g⟩, ?_⟩,
      ⟨⟨by simp [R], ?_, fun w _ _ g _ => hdich g⟩, ?_⟩, le_rfl⟩
    · show (2 * Δ + 2) * (s : ℕ) + (2 * Δ + 1) ≤ (mkC n (f6 B Δ)).depth
      rw [hdep6]; exact hwin_le s
    · intro w h1 h2 g hg hsub
      simp only [R] at hsub h1 h2
      split_ifs at hsub with hs0
      · exact unitary_of_empty g hsub
      · obtain ⟨i, hi, rfl⟩ := hsplit w h1 h2
        rw [l6 s i hsn (by omega), hwin6 s i hi] at hg
        rcases Nat.eq_zero_or_pos i with rfl | hpos
        · simp only [List.singleton_append, List.getD_cons_zero] at hg
          rcases hcolB s hsn hs0 g hg with hb | ⟨q, rfl⟩
          · exact not_pmi_unitary g hb
          · trivial
        · obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
          simp only [List.singleton_append, List.getD_cons_succ] at hg
          rw [List.getD_eq_getElem _ _ (by simp; omega)] at hg
          simp only [List.getElem_replicate] at hg
          obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
          trivial
    · show (2 * Δ + 2) * (s : ℕ) + (2 * Δ + 1) ≤ (mkC n (f7 B k Δ hk perms Ls)).depth
      rw [hdep7]; exact hwin_le s
    · intro w h1 h2 g hg hsub
      simp only [R] at hsub h1 h2
      split_ifs at hsub with hs0
      · exact unitary_of_empty g hsub
      · obtain ⟨i, hi, rfl⟩ := hsplit w h1 h2
        rw [l7 s i hsn (by omega), hwin7 s i hs0 hi] at hg
        have hmem : (win B k Δ perms Ls (cIdx k hk s) s).getD i [] ∈ win B k Δ perms Ls (cIdx k hk s) s := by
          rw [List.getD_eq_getElem _ _ (by rw [win_len G B k Δ perms Ls hLs]; exact hi)]
          exact List.getElem_mem _
        rcases mem_win G B k Δ perms Ls hLs _ s _ hmem with ⟨M, hM, he⟩ | he | he <;> rw [he] at hg
        · rcases (mem_swL M g).mp hg with ⟨e, _, rfl⟩ | ⟨q, _, rfl⟩ <;> trivial
        · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hg
          apply relabel_unitary
          rcases hcolB s hsn hs0 g0 hg0 with hb | ⟨q, rfl⟩
          · exact not_pmi_unitary g0 hb
          · trivial
        · obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hg
          trivial
  · intro s x ρ
    have hsn := s.2
    congr 1
    by_cases hs0 : (s : ℕ) % (k + 1) = 0
    · unfold regionOp
      congr 2
      apply List.map_congr_left
      intro i hi
      have hi' : i < 2 * Δ + 1 := List.mem_range.mp hi
      simp only [R]
      rw [l6 s i hsn (by omega), l7 s i hsn (by omega)]
      simp only [f7, if_pos hs0]
    · have hR : R s = ⟨Finset.univ, (2 * Δ + 2) * s, 2 * Δ + 1⟩ := by simp only [R, if_neg hs0]
      rw [hR, region_univ _ _ _ ([B.layerAt s] ++ List.replicate (2 * Δ) (idleLayer V)) (by simp)
        (fun i hi => by rw [l6 s i hsn (by omega), hwin6 s i hi]),
        region_univ _ _ _ (win B k Δ perms Ls (cIdx k hk s) s) (win_len G B k Δ perms Ls hLs _ _)
        (fun i hi => by rw [l7 s i hsn (by omega), hwin7 s i hs0 hi]),
        win_prod G B k Δ perms Ls hLs]
      simp only [List.map_append, List.reverse_append, List.prod_append, List.map_cons, List.map_nil,
        List.reverse_cons, List.reverse_nil, List.nil_append, List.prod_cons, List.prod_nil,
        Matrix.mul_one]
      rw [lp_idles, Matrix.one_mul]
  · intro w v hv
    simp only [Circuit.gateAt]
    by_cases hwn : w / (2 * Δ + 2) < n
    · set s := w / (2 * Δ + 2) with hs
      have hw : w = (2 * Δ + 2) * s + w % (2 * Δ + 2) := (Nat.div_add_mod w _).symm
      have hi := Nat.mod_lt w (show 0 < 2 * Δ + 2 by omega)
      rw [hw, l6 s _ hwn hi, l7 s _ hwn hi]
      by_cases hs0 : s % (k + 1) = 0
      · simp only [f7, if_pos hs0]
      · by_cases hsepi : w % (2 * Δ + 2) = 2 * Δ + 1
        · rw [hsepi, hsep s]
        · exfalso
          apply hv ⟨s, hwn⟩
          simp only [Rect.InOps, R, if_neg hs0]
          refine ⟨by omega, by omega, Finset.mem_univ v⟩
    · rw [mkC_layerAt_ge n (2 * Δ + 2) _ h6, mkC_layerAt_ge n (2 * Δ + 2) _ h7]
      · by_contra hc; push_neg at hc
        exact hwn ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hc))
      · by_contra hc; push_neg at hc
        exact hwn ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by rw [mul_comm]; exact hc))

theorem wf7 (hB : B.WellFormed) (hcolB : ∀ s, s < B.depth → s % (k + 1) ≠ 0 →
      ∀ g ∈ B.layerAt s, pmiB g = false ∨ ∃ q, g = Gate.idle q) :
    (mkC B.depth (f7 B k Δ hk perms Ls)).WellFormed := by
  have hnomeas : ∀ s, s < B.depth → s % (k + 1) ≠ 0 → ∀ q l, Gate.meas q l ∉ B.layerAt s := by
    intro s hs hs0 q l hm
    rcases hcolB s hs hs0 _ hm with hb | ⟨q', hq'⟩
    · simp [pmiB] at hb
    · cases hq'
  apply mkC_wf2 G B hB (2 * Δ + 2) (by omega) _ (f7_len G B k Δ hk perms Ls hLs)
  · intro s hs L' hL'
    unfold f7 at hL'
    split_ifs at hL' with hs0
    · simp only [f6, List.singleton_append, List.mem_cons, List.mem_replicate] at hL'
      rcases hL' with rfl | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rw [List.mem_append, List.mem_singleton] at hL'
      rcases hL' with hL' | rfl
      · rcases mem_win G B k Δ perms Ls hLs _ s _ hL' with ⟨M, hM, rfl⟩ | rfl | rfl
        · exact Or.inr (Or.inr (Or.inl ⟨M, hM, rfl⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨_, rfl⟩))
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
  · intro s hs q l hm
    unfold f7
    split_ifs with hs0
    · simpa [f6] using hm
    · exact absurd hm (hnomeas s hs hs0 q l)
  · intro s hs
    unfold f7
    split_ifs with hs0
    · simp only [f6, List.flatten_append, List.filterMap_append, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      have : (List.replicate (2 * Δ + 1) (idleLayer V)).flatten.filterMap Gate.measLabel? = [] := by
        induction (2 * Δ + 1) with
        | zero => rfl
        | succ j ih => simp [List.replicate_succ, List.flatten_cons, List.filterMap_append, lab_idle, ih]
      rw [this, List.append_nil]
    · have hB0 : (B.layerAt s).filterMap Gate.measLabel? = [] := by
        rw [List.filterMap_eq_nil_iff]
        intro g hg
        rcases hcolB s hs hs0 g hg with hb | ⟨q, rfl⟩
        · exact measLabel_none_of_not_pmi g hb
        · rfl
      rw [hB0, List.filterMap_eq_nil_iff]
      intro g hg
      obtain ⟨L', hL', hgL⟩ := List.mem_flatten.mp hg
      rw [List.mem_append, List.mem_singleton] at hL'
      rcases hL' with hL' | rfl
      · rcases mem_win G B k Δ perms Ls hLs _ s _ hL' with ⟨M, hM, rfl⟩ | rfl | rfl
        · rcases (mem_swL M g).mp hgL with ⟨e, _, rfl⟩ | ⟨q, _, rfl⟩ <;> rfl
        · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hgL
          rw [relabel_measLabel]
          rcases hcolB s hs hs0 g0 hg0 with hb | ⟨q, rfl⟩
          · exact measLabel_none_of_not_pmi g0 hb
          · rfl
        · obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hgL; rfl
      · obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hgL; rfl

end Reroute

/-! Clifford gates and locality of block circuits -/

def DerivedAll (G : SimpleGraph V) (B : Circuit V) (t : ℕ) (L' : List (Gate V)) : Prop :=
  L' = B.layerAt t ∨ L' = idleLayer V ∨ (∃ b, L' = (B.layerAt t).flatMap (piece b)) ∨
    (∃ M, ValidM G M ∧ L' = swL M) ∨ (∃ σ : Equiv.Perm V, L' = (B.layerAt t).map (relabel σ))

lemma mkC_gate (D m : ℕ) (hm : 0 < m) (f : ℕ → List (List (Gate V))) (hf : ∀ t, (f t).length = m)
    (s : ℕ) (g : Gate V) (hg : g ∈ (mkC D f).layerAt s) :
    ∃ t, t < D ∧ ∃ L' ∈ f t, g ∈ L' := by
  rw [mkC_layerAt' D m hm f hf s] at hg
  split_ifs at hg with h
  · refine ⟨s / m, h, _, ?_, hg⟩
    rw [List.getD_eq_getElem _ _ (by rw [hf]; exact Nat.mod_lt s hm)]
    exact List.getElem_mem _
  · simp at hg

lemma cliff_mkC (G : SimpleGraph V) (B : Circuit V) (hB : ∀ t, ∀ g ∈ B.layerAt t, g.IsCliff)
    (D m : ℕ) (hm : 0 < m) (f : ℕ → List (List (Gate V))) (hf : ∀ t, (f t).length = m)
    (hder : ∀ t < D, ∀ L' ∈ f t, DerivedAll G B t L') :
    ∀ s, ∀ g ∈ (mkC D f).layerAt s, g.IsCliff := by
  intro s g hg
  obtain ⟨t, ht, L', hL', hgL⟩ := mkC_gate D m hm f hf s g hg
  rcases hder t ht L' hL' with rfl | rfl | ⟨b, rfl⟩ | ⟨M, hM, rfl⟩ | ⟨σ, rfl⟩
  · exact hB t g hgL
  · obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hgL; trivial
  · obtain ⟨h0, hh0, hp⟩ := List.mem_flatMap.mp hgL
    rcases (mem_piece b h0 g).mp hp with ⟨_, rfl⟩ | ⟨_, q, _, rfl⟩
    · exact hB t g hh0
    · trivial
  · rcases (mem_swL M g).mp hgL with ⟨e, _, rfl⟩ | ⟨q, _, rfl⟩
    · exact swap_clifford
    · trivial
  · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hgL
    exact relabel_cliff σ g0 (hB t g0 hg0)

lemma derived_all_of (C : Circuit V) (G : SimpleGraph V) (t : ℕ) (L' : List (Gate V))
    (h : Derived C t L') : DerivedAll G C t L' := by
  rcases h with h | h | ⟨b, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl ⟨b, h⟩))

lemma derived_all_of2 (G : SimpleGraph V) (B : Circuit V) (t : ℕ) (L' : List (Gate V))
    (h : Derived2 G B t L') : DerivedAll G B t L' := by
  rcases h with h | h | ⟨M, hM, h⟩ | ⟨σ, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨M, hM, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨σ, h⟩)))

lemma relabel_local (G' G : SimpleGraph V) {k : ℕ} (hk : 0 < k) (c : G'.edgeSet → Fin k) (α : Fin k)
    (σ : Equiv.Perm V)
    (hσ : ∀ a b (h : G'.Adj a b), c ⟨s(a, b), (SimpleGraph.mem_edgeSet G').mpr h⟩ = α → G.Adj (σ a) (σ b))
    (g : Gate V) (hloc : g.IsLocalGate G' id) (hcol : F531.col G' hk c g = α) :
    (relabel σ g).IsLocalGate G id := by
  classical
  cases g with
  | u2 q1 q2 U =>
    have hadj : G'.Adj q1 q2 := hloc
    show G.Adj (σ q1) (σ q2)
    apply hσ q1 q2 hadj
    rw [← hcol]
    simp only [F531.col, dif_pos hadj]
  | ctrl S U =>
    rcases hloc with ⟨hcard, hadj⟩ | ht
    · left
      refine ⟨by rw [Finset.card_map]; exact hcard, ?_⟩
      intro x hx y hy hxy
      rw [Finset.mem_map] at hx hy
      obtain ⟨a, ha, rfl⟩ := hx
      obtain ⟨b, hb, rfl⟩ := hy
      simp only [Equiv.coe_toEmbedding] at hxy ⊢
      have hab : a ≠ b := fun e => hxy (by rw [e])
      have hS : S = {a, b} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        · rw [Finset.card_pair hab]; exact hcard
      have hex : ∃ a b, S = {a, b} ∧ G'.Adj a b := ⟨a, b, hS, hadj a ha b hb hab⟩
      have hspec := hex.choose_spec.choose_spec
      set a' := hex.choose
      set b' := hex.choose_spec.choose
      have hcol' : F531.col G' hk c (Gate.ctrl S U) =
          c ⟨s(a', b'), (SimpleGraph.mem_edgeSet G').mpr hspec.2⟩ := by
        simp only [F531.col, dif_pos hex]
        rfl
      have hsym : s(a, b) = s(a', b') := by
        have h1 : ({a, b} : Finset V) = {a', b'} := by rw [← hS, hspec.1]
        have ha' : a ∈ ({a', b'} : Finset V) := by rw [← h1]; simp
        have hb' : b ∈ ({a', b'} : Finset V) := by rw [← h1]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at ha' hb'
        rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
        · exact absurd rfl hab
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hab
      have hadj' : G'.Adj a b := hadj a ha b hb hab
      apply hσ a b hadj'
      rw [← hcol, hcol']
      congr 1
      exact Subtype.ext hsym
    · right
      intro x
      obtain ⟨cc, A, hA⟩ := ht x
      refine ⟨cc, fun w => A (σ⁻¹ w), ?_⟩
      show permOp σ * U x * permOp σ⁻¹ = cc • tensorOp (fun w => A (σ⁻¹ w))
      rw [hA, Matrix.mul_smul, Matrix.smul_mul, conj_tensorOp]
  | _ => trivial

/-! derived layers of the five block circuits -/

lemma der1 (C : Circuit V) (t : ℕ) : ∀ L' ∈ b1 C t, Derived C t L' := by
  intro L' hL'
  simp only [b1, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL'
  rcases hL' with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)

lemma der2 (C : Circuit V) (t : ℕ) : ∀ L' ∈ b2 C t, Derived C t L' := by
  intro L' hL'
  unfold b2 at hL'
  split_ifs at hL'
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL'
    rcases hL' with rfl | rfl
    · exact der_pPart C t
    · exact der_uPart C t
  · simp only [List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL'
    rcases hL' with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)

lemma der3 (C : Circuit V) (t : ℕ) : ∀ L' ∈ b3 C t, Derived C t L' := by
  intro L' hL'
  simp only [b3, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at hL'
  rcases hL' with rfl | rfl
  · exact der_pPart C t
  · exact der_uPart C t

lemma der4 (C : Circuit V) (k t : ℕ) : ∀ L' ∈ b4 C k t, Derived C t L' := by
  intro L' hL'
  simp only [b4, List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
    List.mem_replicate] at hL'
  rcases hL' with rfl | rfl | h | ⟨_, rfl⟩
  · exact der_pPart C t
  · exact der_uPart C t
  · simp at h
  · exact Or.inr (Or.inl rfl)

lemma der5 (C : Circuit V) (k : ℕ) (col : Gate V → Fin k) (t : ℕ) : ∀ L' ∈ b5 C k col t, Derived C t L' := by
  intro L' hL'
  simp only [b5, List.mem_cons, List.mem_map, List.mem_finRange, true_and] at hL'
  rcases hL' with rfl | ⟨α, rfl⟩
  · exact der_pPart C t
  · exact der_colPart C k col t α

noncomputable def tc (p q : ℝ × ℝ) : ℝ × ℝ := (p.1 * q.1 ^ p.2, p.2 * q.2)

lemma tc_trans (A B Cc : Circuit V) (p q : ℝ × ℝ) (h1 : Gtrsim p.1 p.2 B A) (h2 : Gtrsim q.1 q.2 Cc B)
    (hp : 1 ≤ p.1) : Gtrsim (tc p q).1 (tc p q).2 Cc A :=
  gtrsim_trans A B Cc p.1 p.2 q.1 q.2 h1 h2 hp

lemma tc_one (p q : ℝ × ℝ) (hp : 1 ≤ p.1) (hq : 1 ≤ q.1) (hp2 : 0 < p.2) : 1 ≤ (tc p q).1 :=
  one_le_mul_of_one_le_of_one_le hp (Real.one_le_rpow hq hp2.le)

lemma tc_pos (p q : ℝ × ℝ) (hp2 : 0 < p.2) (hq2 : 0 < q.2) : 0 < (tc p q).2 := mul_pos hp2 hq2

lemma up_gtrsim (Λ lam : ℝ) (A B : Circuit V) (h : Gtrsim Λ lam A B) : Gtrsim (max Λ 1) lam A B :=
  gtrsim_mono Λ _ lam A B h (le_max_left _ _)

end F536

open F531 F536 in
theorem solution (χb Δ : ℕ) :
    ∃ K Λ lam : ℝ, 0 < K ∧ 0 < Λ ∧ 0 < lam ∧
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G' G : SimpleGraph V),
        edgeChromaticNumber G' ≤ χb → DeltaReduces G' G Δ →
        ∀ C' : Circuit V, C'.IsCliffordCircuit → C'.IsGLocal G' →
          ∃ C : Circuit V, C.IsCliffordCircuit ∧ C.IsGLocal G ∧
            (C.depth : ℝ) ≤ K * C'.depth ∧ Gtrsim Λ lam C' C ∧ Gtrsim Λ lam C C' := by
  set k₀ := max χb 1 with hk₀
  have hk : 0 < k₀ := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hk1 : 1 ≤ k₀ := hk
  obtain ⟨Λa, la, hΛa, hla, Ha⟩ := lemma_5_2_4 1
  obtain ⟨Λb, lb, hΛb, hlb, Hb⟩ := lemma_5_2_4 (k₀ - 1)
  obtain ⟨Λc, lc, hΛc, hlc, Hc⟩ := lemma_5_2_4 (2 * Δ + 1)
  obtain ⟨Λd, ld, hΛd, hld, Hd⟩ := lemma_5_2_5 2
  obtain ⟨Λe, le, hΛe, hle, He⟩ := lemma_5_2_5 k₀
  obtain ⟨Λf, lf, hΛf, hlf, Hf⟩ := lemma_5_2_5 (2 * Δ + 1)
  set Pa : ℝ × ℝ := (max Λa 1, la) with hPa
  set Pb : ℝ × ℝ := (max Λb 1, lb) with hPb
  set Pc : ℝ × ℝ := (max Λc 1, lc) with hPc
  set Pd : ℝ × ℝ := (max Λd 1, ld) with hPd
  set Pe : ℝ × ℝ := (max Λe 1, le) with hPe
  set Pf : ℝ × ℝ := (max Λf 1, lf) with hPf
  set P1 : ℝ × ℝ := (1, 1) with hP1
  set Q1 := tc (tc (tc (tc (tc (tc Pa Pd) Pd) Pb) Pe) Pc) Pf with hQ1
  set Q2 := tc Pf (tc P1 (tc Pe (tc P1 (tc Pd (tc Pd P1))))) with hQ2
  have o : ∀ x : ℝ, 1 ≤ max x 1 := fun x => le_max_right _ _
  have hQ1a : 1 ≤ Q1.1 := by
    simp only [hQ1]
    refine tc_one _ _ ?_ (o _) ?_
    · refine tc_one _ _ ?_ (o _) ?_
      · refine tc_one _ _ ?_ (o _) ?_
        · refine tc_one _ _ ?_ (o _) ?_
          · refine tc_one _ _ ?_ (o _) ?_
            · exact tc_one _ _ (o _) (o _) hla
            · exact tc_pos _ _ hla hld
          · exact tc_pos _ _ (tc_pos _ _ hla hld) hld
        · exact tc_pos _ _ (tc_pos _ _ (tc_pos _ _ hla hld) hld) hlb
      · exact tc_pos _ _ (tc_pos _ _ (tc_pos _ _ (tc_pos _ _ hla hld) hld) hlb) hle
    · exact tc_pos _ _ (tc_pos _ _ (tc_pos _ _ (tc_pos _ _ (tc_pos _ _ hla hld) hld) hlb) hle) hlc
  have hQ1b : 0 < Q1.2 := by
    simp only [hQ1]
    exact tc_pos _ _ (tc_pos _ _ (tc_pos _ _ (tc_pos _ _ (tc_pos _ _ (tc_pos _ _ hla hld) hld) hlb) hle) hlc) hlf
  have h11 : (1 : ℝ) ≤ P1.1 := le_rfl
  have h12 : (0 : ℝ) < P1.2 := one_pos
  have hQ2a : 1 ≤ Q2.1 := by
    simp only [hQ2]
    refine tc_one _ _ (o _) ?_ hlf
    refine tc_one _ _ h11 ?_ h12
    refine tc_one _ _ (o _) ?_ hle
    refine tc_one _ _ h11 ?_ h12
    refine tc_one _ _ (o _) ?_ hld
    exact tc_one _ _ (o _) h11 hld
  have hQ2b : 0 < Q2.2 := by
    simp only [hQ2]
    exact tc_pos _ _ hlf (tc_pos _ _ h12 (tc_pos _ _ hle (tc_pos _ _ h12 (tc_pos _ _ hld (tc_pos _ _ hld h12)))))
  refine ⟨((2 * Δ + 2) * (k₀ + 1) : ℕ), max Q1.1 Q2.1, min Q1.2 Q2.2, by positivity,
    lt_of_lt_of_le one_pos (le_trans hQ1a (le_max_left _ _)), lt_min hQ1b hQ2b, ?_⟩
  intro V _ _ G' G hχ hred C' hC' hloc
  classical
  obtain ⟨c, hc, π, hπE, hπD⟩ := hred
  have hle' : edgeChromaticNumber G' ≤ k₀ := le_trans hχ (le_max_left _ _)
  let c₀ : G'.edgeSet → Fin k₀ := fun e => Fin.castLE hle' (c e)
  set cl : Gate V → Fin k₀ := F531.col G' hk c₀ with hcl
  set D := C'.depth with hD
  have hCw : C'.WellFormed := hC'.1
  have hCc : ∀ t, ∀ g ∈ C'.layerAt t, g.IsCliff := hC'.2
  have hlocL : ∀ t, ∀ g ∈ C'.layerAt t, g.IsLocalGate G' id := hloc
  -- the circuits
  set C₁ := mkC D (b1 C') with hC₁
  set C₂ := mkC D (b2 C') with hC₂
  set C₃ := mkC D (b3 C') with hC₃
  set C₄ := mkC D (b4 C' k₀) with hC₄
  set B := mkC D (b5 C' k₀ cl) with hB
  let perms : Fin k₀ → Equiv.Perm V := fun α => if h : (α : ℕ) < (edgeChromaticNumber G') then π ⟨α, h⟩ else 1
  let Ls : Fin k₀ → List (List (V × V)) := fun α =>
    if h : (α : ℕ) < (edgeChromaticNumber G') then Classical.choose (hπD ⟨α, h⟩) else []
  have hLs : ∀ α, (Ls α).length ≤ Δ ∧ (∀ M ∈ Ls α, ValidM G M) ∧ perms α = ((Ls α).map sig).prod := by
    intro α
    by_cases h : (α : ℕ) < (edgeChromaticNumber G')
    · have hs := Classical.choose_spec (hπD ⟨α, h⟩)
      simp only [Ls, perms, dif_pos h]
      exact ⟨hs.1, fun M hM => hs.2.1 M hM, hs.2.2⟩
    · simp only [Ls, perms, dif_neg h]
      exact ⟨Nat.zero_le _, fun M hM => by simp at hM, by simp⟩
  set C₆ := mkC B.depth (f6 B Δ) with hC₆
  set C₇ := mkC B.depth (f7 B k₀ Δ hk perms Ls) with hC₇
  -- well-formedness
  have w1 : C₁.WellFormed := wf1 C' hCw
  have w2 : C₂.WellFormed := wf2 C' hCw
  have w3 : C₃.WellFormed := wf3 C' hCw
  have w4 : C₄.WellFormed := wf4 C' k₀ hCw hk1
  have w5 : B.WellFormed := wf5 C' k₀ cl hCw hk1
  have hBdep : B.depth = (k₀ + 1) * D := mkC_depth D (k₀ + 1) _ (b5_len C' k₀ cl)
  have hBlay : ∀ s, s < B.depth → s % (k₀ + 1) ≠ 0 →
      B.layerAt s = colPart cl (C'.layerAt (s / (k₀ + 1))) ⟨s % (k₀ + 1) - 1, by
        have := Nat.mod_lt s (show 0 < k₀ + 1 by omega); omega⟩ := by
    intro s hs hs0
    have ht : s / (k₀ + 1) < D := by rw [hBdep] at hs; exact Nat.div_lt_of_lt_mul hs
    have hi : s % (k₀ + 1) - 1 < k₀ := by have := Nat.mod_lt s (show 0 < k₀ + 1 by omega); omega
    have := mkC_layerAt D (k₀ + 1) _ (b5_len C' k₀ cl) (s / (k₀ + 1)) (1 + (s % (k₀ + 1) - 1)) ht (by omega)
    rw [b5_get C' k₀ cl _ _ hi, show 1 + (s % (k₀ + 1) - 1) = s % (k₀ + 1) by omega,
      Nat.div_add_mod] at this
    exact this
  have hcolB : ∀ s, s < B.depth → s % (k₀ + 1) ≠ 0 →
      ∀ g ∈ B.layerAt s, pmiB g = false ∨ ∃ q, g = Gate.idle q := by
    intro s hs hs0 g hg
    rw [hBlay s hs hs0, colPart_eq] at hg
    obtain ⟨h0, _, hb⟩ := mem_piece' _ _ g hg
    rcases hb with ⟨hb, rfl⟩ | ⟨q, rfl⟩
    · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hb
      exact Or.inl hb.1
    · exact Or.inr ⟨q, rfl⟩
  have w6 : C₆.WellFormed := by
    apply mkC_wf B w5 (2 * Δ + 2) (by omega) _ (f6_len G B k₀ Δ perms Ls hLs)
    · intro s _ L' hL'
      simp only [f6, List.singleton_append, List.mem_cons, List.mem_replicate] at hL'
      rcases hL' with rfl | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · intro s _ q l hm; simpa [f6] using hm
    · intro s _
      simp only [f6, List.flatten_append, List.filterMap_append, List.flatten_cons, List.flatten_nil,
        List.append_nil]
      have : (List.replicate (2 * Δ + 1) (idleLayer V)).flatten.filterMap Gate.measLabel? = [] := by
        induction (2 * Δ + 1) with
        | zero => rfl
        | succ j ih => simp [List.replicate_succ, List.flatten_cons, List.filterMap_append, lab_idle, ih]
      rw [this, List.append_nil]
  have w7 : C₇.WellFormed := wf7 G B k₀ Δ hk perms Ls hLs w5 hcolB
  -- Clifford
  have cl1 : C₁.IsCliffordCircuit := ⟨w1, cliff_mkC G C' hCc D 2 (by norm_num) _ (b1_len C')
    (fun t _ L' hL' => derived_all_of C' G t L' (der1 C' t L' hL'))⟩
  have cl2 : C₂.IsCliffordCircuit := ⟨w2, cliff_mkC G C' hCc D 2 (by norm_num) _ (b2_len C')
    (fun t _ L' hL' => derived_all_of C' G t L' (der2 C' t L' hL'))⟩
  have cl3 : C₃.IsCliffordCircuit := ⟨w3, cliff_mkC G C' hCc D 2 (by norm_num) _ (b3_len C')
    (fun t _ L' hL' => derived_all_of C' G t L' (der3 C' t L' hL'))⟩
  have cl4 : C₄.IsCliffordCircuit := ⟨w4, cliff_mkC G C' hCc D (k₀ + 1) (by omega) _ (b4_len C' k₀ hk1)
    (fun t _ L' hL' => derived_all_of C' G t L' (der4 C' k₀ t L' hL'))⟩
  have cl5 : B.IsCliffordCircuit := ⟨w5, cliff_mkC G C' hCc D (k₀ + 1) (by omega) _ (b5_len C' k₀ cl)
    (fun t _ L' hL' => derived_all_of C' G t L' (der5 C' k₀ cl t L' hL'))⟩
  have cl6 : C₆.IsCliffordCircuit := by
    refine ⟨w6, cliff_mkC G B cl5.2 B.depth (2 * Δ + 2) (by omega) _ (f6_len G B k₀ Δ perms Ls hLs) ?_⟩
    intro s _ L' hL'
    simp only [f6, List.singleton_append, List.mem_cons, List.mem_replicate] at hL'
    rcases hL' with rfl | ⟨_, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
  have cl7 : C₇.IsCliffordCircuit := by
    refine ⟨w7, cliff_mkC G B cl5.2 B.depth (2 * Δ + 2) (by omega) _ (f7_len G B k₀ Δ hk perms Ls hLs) ?_⟩
    intro s _ L' hL'
    unfold f7 at hL'
    split_ifs at hL' with hs0
    · simp only [f6, List.singleton_append, List.mem_cons, List.mem_replicate] at hL'
      rcases hL' with rfl | ⟨_, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
    · rw [List.mem_append, List.mem_singleton] at hL'
      rcases hL' with hL' | rfl
      · rcases mem_win G B k₀ Δ perms Ls hLs _ s _ hL' with ⟨M, hM, rfl⟩ | rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨M, hM, rfl⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨_, rfl⟩)))
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
  -- moves
  have m12 : IsSubstitutionMove 2 C₁ C₂ := by
    apply sub2 C' hCw (fun t => t % 2 = 0) (b1 C') (b2 C') (b1_len C') (b2_len C')
    · intro t h; exact ⟨rfl, by simp [b2, h]⟩
    · intro t h; simp [b1, b2, h]
    · intro t t' h1 h2 hne; omega
  have m23 : IsSubstitutionMove 2 C₂ C₃ := by
    apply sub2 C' hCw (fun t => t % 2 = 1) (b2 C') (b3 C') (b2_len C') (b3_len C')
    · intro t h; exact ⟨by simp [b2, show t % 2 ≠ 0 by omega], rfl⟩
    · intro t h; simp [b2, b3, show t % 2 = 0 by omega]
    · intro t t' h1 h2 hne; omega
  have m45 : IsSubstitutionMove k₀ C₄ B := subk C' hCw k₀ hk1 cl
  have m67 : IsSubstitutionMove (2 * Δ + 1) C₆ C₇ := subR G B k₀ Δ hk perms Ls hLs hcolB
  have i01 : IsInflationMove 1 C' C₁ := infl1 C'
  have i34 : IsInflationMove (k₀ - 1) C₃ C₄ := infl4 C' k₀
  have i56 : IsInflationMove (2 * Δ + 1) B C₆ := by
    refine ⟨(List.range B.depth).map (fun s => [B.layerAt s]), ?_, ?_, ?_⟩
    · intro b hb; obtain ⟨t, _, rfl⟩ := List.mem_map.mp hb; simp
    · rw [flatten_map_single, ← layers_eq' B]
    · simp only [hC₆, mkC, List.flatMap_def, List.map_map]
      rfl
  -- direction C₇ ≳ C'
  have g1 : Gtrsim Pa.1 Pa.2 C₁ C' := up_gtrsim _ _ _ _ (Ha C' C₁ hCw i01)
  have g2 : Gtrsim Pd.1 Pd.2 C₂ C₁ := up_gtrsim _ _ _ _ (Hd C₁ C₂ cl1 cl2 m12)
  have g3 : Gtrsim Pd.1 Pd.2 C₃ C₂ := up_gtrsim _ _ _ _ (Hd C₂ C₃ cl2 cl3 m23)
  have g4 : Gtrsim Pb.1 Pb.2 C₄ C₃ := up_gtrsim _ _ _ _ (Hb C₃ C₄ w3 i34)
  have g5 : Gtrsim Pe.1 Pe.2 B C₄ := up_gtrsim _ _ _ _ (He C₄ B cl4 cl5 m45)
  have g6 : Gtrsim Pc.1 Pc.2 C₆ B := up_gtrsim _ _ _ _ (Hc B C₆ w5 i56)
  have g7 : Gtrsim Pf.1 Pf.2 C₇ C₆ := up_gtrsim _ _ _ _ (Hf C₆ C₇ cl6 cl7 m67)
  have r2 := tc_trans C' C₁ C₂ Pa Pd g1 g2 (o _)
  have r3 := tc_trans C' C₂ C₃ _ Pd r2 g3 (tc_one _ _ (o _) (o _) hla)
  have r4 := tc_trans C' C₃ C₄ _ Pb r3 g4
    (tc_one _ _ (tc_one _ _ (o _) (o _) hla) (o _) (tc_pos _ _ hla hld))
  have r5 := tc_trans C' C₄ B _ Pe r4 g5
    (tc_one _ _ (tc_one _ _ (tc_one _ _ (o _) (o _) hla) (o _) (tc_pos _ _ hla hld)) (o _)
      (tc_pos _ _ (tc_pos _ _ hla hld) hld))
  have r6 := tc_trans C' B C₆ _ Pc r5 g6
    (tc_one _ _ (tc_one _ _ (tc_one _ _ (tc_one _ _ (o _) (o _) hla) (o _) (tc_pos _ _ hla hld)) (o _)
      (tc_pos _ _ (tc_pos _ _ hla hld) hld)) (o _) (tc_pos _ _ (tc_pos _ _ (tc_pos _ _ hla hld) hld) hlb))
  have r7 : Gtrsim Q1.1 Q1.2 C₇ C' := tc_trans C' C₆ C₇ _ Pf r6 g7
    (tc_one _ _ (tc_one _ _ (tc_one _ _ (tc_one _ _ (tc_one _ _ (o _) (o _) hla) (o _) (tc_pos _ _ hla hld))
      (o _) (tc_pos _ _ (tc_pos _ _ hla hld) hld)) (o _)
      (tc_pos _ _ (tc_pos _ _ (tc_pos _ _ hla hld) hld) hlb)) (o _)
      (tc_pos _ _ (tc_pos _ _ (tc_pos _ _ (tc_pos _ _ hla hld) hld) hlb) hle))
  -- direction C' ≳ C₇
  have h1 : Gtrsim P1.1 P1.2 C' C₁ := by
    apply rev_infl C' 1 1 D le_rfl (by ring) (b1 C') (fun t => rfl)
    intro t _
    simp [b1]
  have h2 : Gtrsim Pd.1 Pd.2 C₁ C₂ := up_gtrsim _ _ _ _ (Hd C₂ C₁ cl2 cl1 (sub_symm 2 C₁ C₂ m12))
  have h3 : Gtrsim Pd.1 Pd.2 C₂ C₃ := up_gtrsim _ _ _ _ (Hd C₃ C₂ cl3 cl2 (sub_symm 2 C₂ C₃ m23))
  have h4 : Gtrsim P1.1 P1.2 C₃ C₄ := by
    apply rev_infl C₃ 2 (k₀ - 1) D (by norm_num) (mkC_depth D 2 _ (b3_len C')) (b4 C' k₀)
      (fun t => by rw [b4_len C' k₀ hk1]; omega)
    intro t ht
    have e0 := mkC_layerAt D 2 _ (b3_len C') t 0 ht (by norm_num)
    have e1 := mkC_layerAt D 2 _ (b3_len C') t 1 ht (by norm_num)
    simp only [b4, b3, List.getD_cons_zero, List.getD_cons_succ] at e0 e1 ⊢
    simp only [List.range_succ, List.range_zero, List.nil_append, List.map_cons, List.map_nil,
      List.cons_append, List.singleton_append]
    rw [e0, e1]
  have h5 : Gtrsim Pe.1 Pe.2 C₄ B := up_gtrsim _ _ _ _ (He B C₄ cl5 cl4 (sub_symm k₀ C₄ B m45))
  have h6 : Gtrsim P1.1 P1.2 B C₆ := by
    apply rev_infl B 1 (2 * Δ + 1) B.depth le_rfl (by ring) (f6 B Δ)
      (fun t => by rw [f6_len G B k₀ Δ perms Ls hLs]; ring)
    intro t _
    simp [f6]
  have h7 : Gtrsim Pf.1 Pf.2 C₆ C₇ := up_gtrsim _ _ _ _ (Hf C₇ C₆ cl7 cl6 (sub_symm _ C₆ C₇ m67))
  have s2 := tc_trans C₂ C₁ C' Pd P1 h2 h1 (o _)
  have s3 := tc_trans C₃ C₂ C' Pd _ h3 s2 (o _)
  have s4 := tc_trans C₄ C₃ C' P1 _ h4 s3 h11
  have s5 := tc_trans B C₄ C' Pe _ h5 s4 (o _)
  have s6 := tc_trans C₆ B C' P1 _ h6 s5 h11
  have s7 : Gtrsim Q2.1 Q2.2 C' C₇ := tc_trans C₇ C₆ C' Pf _ h7 s6 (o _)
  -- G-locality of the final circuit
  have hloc7 : C₇.IsGLocal G := by
    intro s g hg
    obtain ⟨t, ht, L', hL', hgL⟩ := mkC_gate B.depth (2 * Δ + 2) (by omega) _
      (f7_len G B k₀ Δ hk perms Ls hLs) s g hg
    unfold f7 at hL'
    split_ifs at hL' with hs0
    · simp only [f6, List.singleton_append, List.mem_cons, List.mem_replicate] at hL'
      rcases hL' with rfl | ⟨_, rfl⟩
      · -- a preparation / measurement layer
        have htD : t / (k₀ + 1) < D := by rw [hBdep] at ht; exact Nat.div_lt_of_lt_mul ht
        have := mkC_layerAt D (k₀ + 1) _ (b5_len C' k₀ cl) (t / (k₀ + 1)) 0 htD (by omega)
        rw [Nat.add_zero, show (k₀ + 1) * (t / (k₀ + 1)) = t by
          rw [Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero hs0)]] at this
        rw [this] at hgL
        simp only [b5, List.getD_cons_zero, pPart_eq] at hgL
        obtain ⟨h0, _, hb⟩ := mem_piece' _ _ g hgL
        rcases hb with ⟨hb, rfl⟩ | ⟨q, rfl⟩
        · cases g with
          | u2 a b U => simp [pmiB] at hb
          | ctrl S U => simp [pmiB] at hb
          | _ => trivial
        · trivial
      · obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hgL; trivial
    · rw [List.mem_append, List.mem_singleton] at hL'
      rcases hL' with hL' | rfl
      · rcases mem_win G B k₀ Δ perms Ls hLs _ t _ hL' with ⟨M, hM, rfl⟩ | rfl | rfl
        · rcases (mem_swL M g).mp hgL with ⟨e, he, rfl⟩ | ⟨q, _, rfl⟩
          · exact hM.1 e he
          · trivial
        · obtain ⟨g0, hg0, rfl⟩ := List.mem_map.mp hgL
          have hcI : (cIdx k₀ hk t : Fin k₀) = ⟨t % (k₀ + 1) - 1, by
              have := Nat.mod_lt t (show 0 < k₀ + 1 by omega); omega⟩ := by
            apply Fin.ext
            simp only [cIdx]
            apply Nat.mod_eq_of_lt
            have := Nat.mod_lt t (show 0 < k₀ + 1 by omega)
            omega
          rw [hBlay t ht hs0, colPart_eq] at hg0
          obtain ⟨h0, hh0, hb⟩ := mem_piece' _ _ g0 hg0
          rcases hb with ⟨hb, rfl⟩ | ⟨q, rfl⟩
          · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hb
            rw [hcI]
            apply relabel_local G' G hk c₀ _ _ _ g0 (hlocL _ g0 hh0) hb.2
            intro a b hab hca
            set α' : Fin k₀ := ⟨t % (k₀ + 1) - 1, _⟩ with hα'
            have hval : ((c ⟨s(a, b), (SimpleGraph.mem_edgeSet G').mpr hab⟩ : Fin (edgeChromaticNumber G')) : ℕ) = (α' : ℕ) := by
              have := congrArg Fin.val hca
              simpa [c₀] using this
            have hlt : (α' : ℕ) < (edgeChromaticNumber G') := by
              rw [← hval]; exact (c ⟨s(a, b), _⟩).2
            have hceq : c ⟨s(a, b), (SimpleGraph.mem_edgeSet G').mpr hab⟩ = ⟨α', hlt⟩ := Fin.ext hval
            have hmem := hπE ⟨α', hlt⟩ ⟨s(a, b), (SimpleGraph.mem_edgeSet G').mpr hab⟩ hceq
            simp only [Sym2.map_pair_eq, SimpleGraph.mem_edgeSet] at hmem
            simp only [perms, dif_pos hlt]
            exact hmem
          · trivial
        · obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hgL; trivial
      · obtain ⟨q, rfl⟩ := (mem_idleLayer g).mp hgL; trivial
  have hdep7 : C₇.depth = (2 * Δ + 2) * B.depth := mkC_depth _ _ _ (f7_len G B k₀ Δ hk perms Ls hLs)
  refine ⟨C₇, cl7, hloc7, ?_, ?_, ?_⟩
  · rw [hdep7, hBdep]
    push_cast
    ring_nf
    exact le_refl _
  · exact gtrsim_mono_lam _ _ _ _ _ (gtrsim_mono _ _ _ _ _ s7 (le_max_right _ _)) (min_le_right _ _)
      (lt_min hQ1b hQ2b)
  · exact gtrsim_mono_lam _ _ _ _ _ (gtrsim_mono _ _ _ _ _ r7 (le_max_left _ _)) (min_le_left _ _)
      (lt_min hQ1b hQ2b)
