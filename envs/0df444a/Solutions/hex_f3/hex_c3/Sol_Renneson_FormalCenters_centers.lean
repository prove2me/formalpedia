-- Prove2me | solution 1 for Renneson.FormalCenters.centers
-- status  : ACCEPTED   (prove)
-- author  : @jarfo
-- created : 2026-12-14T18:26:16.095366+00:00
-- url     : https://prove2.me/submissions/2b76a4f4-4f15-4f79-8999-8e5c7264757c

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Log
import Mathlib.Data.Real.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02
import Theorems.hex_08.hex_b7.Thm_Renneson_FormalCenters_short_at_six
import Theorems.hex_ac.hex_93.Thm_Renneson_Research_Modulus_SignedRows_Board_difference
import Theorems.hex_cb.hex_e2.Thm_Renneson_Research_Modulus_SignedRows_Fixed_balanced_strict
import Theorems.hex_b3.hex_c4.Thm_Renneson_Research_Modulus_SignedRows_bollobas
import Theorems.hex_50.hex_6f.Thm_Renneson_Research_Modulus_subword_eq_of_valid

namespace Renneson

section -- ExchangePacking
namespace Research.Modulus
open Finset

/-- A word of the right size and sum is the original squarefree multiset. -/
theorem word_eq_of_valid {N : ℕ} {A : Finset (ZMod N)} (hv : Valid A)
    {w : Multiset (ZMod N)} (hw : ∀ x ∈ w, x ∈ A)
    (hlen : w.card = A.card) (hs : w.sum = A.val.sum) : w = A.val := by
  classical
  have counts : ∀ x ∈ A, w.count x = 1 := by
    apply hv w.count
    · exact (Multiset.sum_count_eq_card hw).trans hlen
    · have hsub : w.toFinset ⊆ A := fun x hx => hw x (Multiset.mem_toFinset.mp hx)
      rw [← Finset.sum_multiset_count_of_subset w A hsub, hs]
      change A.val.sum = (A.val.map id).sum
      rw [Multiset.map_id]
  apply Multiset.ext'
  intro x
  by_cases hx : x ∈ A
  · rw [counts x hx, Multiset.count_eq_one_of_mem A.nodup hx]
  · have hxw : x ∉ w := fun h => hx (hw x h)
    rw [Multiset.count_eq_zero_of_notMem hxw,
      Multiset.count_eq_zero_of_notMem (show x ∉ A.val from hx)]

end Research.Modulus
end

section -- EndpointWitnesses
namespace Research.Modulus.Witness

variable {N : ℕ} [NeZero N]

/-- Anchored sums distinguish subsets of all labels other than the anchor. -/
theorem anchored_sum_injective {M : ℕ} [NeZero M] {A : Finset (ZMod M)}
    (hv : Valid A) {a : ZMod M} (ha : a ∈ A) :
    (↑(A.erase a).powerset : Set (Finset (ZMod M))).InjOn
      (fun S => S.val.sum-S.card • a) := by
  classical
  let B := A.erase a
  let eval (S : Finset (ZMod M)) := S.val.sum-S.card • a
  have direction (S T : Finset (ZMod M)) (hs : S ⊆ B) (ht : T ⊆ B)
      (len : T.card ≤ S.card) (eq : eval S=eval T) : S=T := by
    let k := S.card-T.card
    have slots : k+T.card=S.card := Nat.sub_add_cancel len
    have mem : ∀ x ∈ T.val+Multiset.replicate k a, x ∈ A := by
      intro x hx
      rcases Multiset.mem_add.mp hx with hx | hx
      · exact Finset.mem_of_mem_erase (ht hx)
      · exact Multiset.eq_of_mem_replicate hx ▸ ha
    have length : (T.val+Multiset.replicate k a).card=S.val.card := by
      simpa [add_comm,Multiset.card_add] using slots
    have sum : (T.val+Multiset.replicate k a).sum=S.val.sum := by
      change S.val.sum-S.card • a=T.val.sum-T.card • a at eq
      rw [← slots,add_smul] at eq
      rw [Multiset.sum_add,Multiset.sum_replicate]
      abel_nf at eq ⊢
      linear_combination -eq
    have same := subword_eq_of_valid hv
      (Finset.val_le_iff.mpr (hs.trans (Finset.erase_subset a A))) mem length sum
    have non (U : Finset (ZMod M)) (h : U ⊆ B) : ∀ x ∈ U.val, x ≠ a :=
      fun x hx => (Finset.mem_erase.mp (h hx)).1
    have empty : (Multiset.replicate k a).filter (· ≠ a)=0 :=
      Multiset.filter_eq_nil.mpr (fun x hx => not_not.mpr (Multiset.eq_of_mem_replicate hx))
    have same' := congrArg (fun w : Multiset (ZMod M) => w.filter (· ≠ a)) same
    simp only [Multiset.filter_add, Multiset.filter_eq_self.mpr (non T ht),
      Multiset.filter_eq_self.mpr (non S hs),empty,add_zero] at same'
    exact Finset.val_inj.mp same'.symm
  have inj : (↑B.powerset : Set (Finset (ZMod M))).InjOn eval := by
    intro S hS T hT eq
    have hs := Finset.mem_powerset.mp hS
    have ht := Finset.mem_powerset.mp hT
    rcases le_total T.card S.card with h | h
    · exact direction S T hs ht h eq
    · exact (direction T S ht hs h eq.symm).symm
  exact inj

end Research.Modulus.Witness
end

section -- FormalCuts.Words
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

theorem unique_of_valid {M : ℕ} {A : Finset (ZMod M)}
    (hv : Research.Modulus.Valid A) : UniqueSums A := by
  intro v w hsub hw h
  exact (Research.Modulus.subword_eq_of_valid hv hsub hw
    (congrArg Prod.snd h).symm (congrArg Prod.fst h).symm).symm

variable {A S T : Finset G} {a b : G} {v w : Multiset G} {z : G × ℕ}

lemma val_complement (h : S ⊆ A) :
    wordVal (A\S).val + wordVal S.val = wordVal A.val := by
  ext
  · simp only [wordVal, Prod.fst_add, sum_val]
    exact sum_sdiff h
  · exact card_sdiff_add_card_eq_card h

section
omit [AddCommGroup G] [DecidableEq G]
lemma Supported.of_sub (h : S ⊆ A) : Supported A S.val := fun _ hx => h hx

lemma Supported.cons (ha : a ∈ A) (h : Supported A w) : Supported A (a ::ₘ w) := by
  intro x hx
  rcases Multiset.mem_cons.mp hx with rfl | hx
  · exact ha
  · exact h x hx

lemma Supported.add (h : Supported A w) (g : Supported A v) : Supported A (w+v) := by
  intro x hx
  exact (Multiset.mem_add.mp hx).elim (h x) (g x)

end

end
end FormalCuts
end

section -- FormalCuts.Index
namespace FormalCuts

open Finset
noncomputable section
open scoped Classical
variable {G : Type*} [DecidableEq G]
variable {A S P Q : Finset G} {a b : G}

def cylinder (A P Q : Finset G) :=
  A.powerset.filter (fun S => P ⊆ S ∧ Disjoint S Q)

theorem cylinder_card (hp : P ⊆ A) (hq : Q ⊆ A) (hd : Disjoint P Q) :
    (cylinder A P Q).card = 2^(A.card-(P.card+Q.card)) := by
  calc
    _ = (A\(P∪Q)).powerset.card := by
      refine card_bij' (fun S _ => S\P) (fun U _ => U∪P) ?_ ?_ ?_ ?_
      · intro S hs
        obtain ⟨hs,hp',hd'⟩ := mem_filter.mp hs
        refine mem_powerset.mpr ?_
        intro x hx
        obtain ⟨hx,hp''⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨mem_powerset.mp hs hx, fun hm =>
          (mem_union.mp hm).elim hp'' (disjoint_left.mp hd' hx)⟩
      · intro U hu
        have h := mem_powerset.mp hu
        refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset (h.trans sdiff_subset) hp),
          subset_union_right, disjoint_left.mpr ?_⟩
        intro x hx xq
        exact (mem_union.mp hx).elim (fun k => (mem_sdiff.mp (h k)).2 (mem_union_right P xq))
          (fun k => disjoint_left.mp hd k xq)
      · intro S hs
        exact sdiff_union_of_subset (mem_filter.mp hs).2.1
      · intro U hu
        have h := mem_powerset.mp hu
        ext x
        rw [mem_sdiff,mem_union]
        exact ⟨fun h => h.1.resolve_right h.2, fun hx =>
          ⟨.inl hx,fun xp => (mem_sdiff.mp (h hx)).2 (mem_union_left Q xp)⟩⟩
    _ = _ := by
      rw [card_powerset, card_sdiff_of_subset (union_subset hp hq), card_union_of_disjoint hd]

end
end FormalCuts
end

section -- FormalRows.Permutation
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

def ratio (p q : ℕ) : ℚ := ((p+q).choose p : ℚ) / 2^(p+q)

theorem choose_pos (p q : ℕ) : (0 : ℚ) < (p+q).choose p := by
  exact_mod_cast Nat.choose_pos (Nat.le_add_right p q)

theorem cost_pos (p q : ℕ) : 0 < cost p q :=
  div_pos one_pos (choose_pos p q)

theorem mass_pos (p q : ℕ) : 0 < mass p q := by
  unfold mass
  positivity

theorem ratio_mul_cost (p q : ℕ) : ratio p q * cost p q = mass p q := by
  have hc := (choose_pos p q).ne'
  unfold ratio cost mass
  field_simp

variable {α ι : Type*}

variable [Fintype α]

variable [DecidableEq α]

theorem mass_bound {s : Finset ι} {P Q : ι → Finset α}
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) (h : Crossing s P Q)
    {c : ℚ} (hc : 0 ≤ c) (hr : ∀ i ∈ s, ratio (P i).card (Q i).card ≤ c) :
    ∑ i ∈ s, mass (P i).card (Q i).card ≤ c := by
  calc
    _ ≤ ∑ i ∈ s, c * cost (P i).card (Q i).card := by
      apply sum_le_sum
      intro i hi
      rw [← ratio_mul_cost]
      exact mul_le_mul_of_nonneg_right (hr i hi) (cost_pos _ _).le
    _ ≤ c := by rw [← mul_sum]; exact mul_le_of_le_one_right hc (bollobas hd h)

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Ratios
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

theorem ratio_from {k : ℕ} {c : ℚ} (hc : 0 ≤ c)
    (base : (k.choose (k / 2) : ℚ) ≤ c * 2^k)
    {p q : ℕ} (size : k ≤ p + q) : ratio p q ≤ c := by
  have bound (n : ℕ) (hn : k ≤ n) : ∀ i : ℕ, (n.choose i : ℚ) ≤ c * 2^n := by
    induction n, hn using Nat.le_induction with
    | base =>
      intro i
      exact (show (k.choose i : ℚ) ≤ k.choose (k/2) by
        exact_mod_cast Nat.choose_le_middle i k).trans base
    | succ n _ ih =>
      intro i
      rw [pow_succ]
      have h : 0 ≤ c * 2^n := by positivity
      cases i with
      | zero =>
        have hz := ih 0
        simp only [Nat.choose_zero_right, Nat.cast_one] at hz ⊢
        linarith
      | succ i =>
        rw [Nat.choose_succ_succ, Nat.cast_add]
        linarith [ih i, ih (i+1)]
  exact (div_le_iff₀ (by positivity : 0 < (2:ℚ)^(p+q))).mpr (bound _ size p)

theorem ratio_one {p q : ℕ} (h : 1 ≤ p+q) : ratio p q ≤ 1/2 :=
  ratio_from (by norm_num) (by norm_num [Nat.choose]) h

theorem mass_remove (p q i j : ℕ) :
    mass (p+i) (q+j) = mass i j * mass p q := by
  unfold mass
  rw [show p + i + (q + j) = i + j + (p + q) by omega, pow_add]
  ring

end
end Research.Modulus.SignedRows
end

section -- FormalRows.Fixed
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem val_sum_id {G : Type*} [AddCommGroup G] (s : Finset G) :
    s.val.sum = ∑ x ∈ s, x := by
  rw [sum_eq_multiset_sum]; exact (congrArg Multiset.sum (Multiset.map_id _)).symm

theorem cross_of_disp (hv : Valid A) {L R S T : Finset (ZMod N)}
    (hL : L ⊆ A) (hR : R ⊆ A) (hS : S ⊆ A) (hT : T ⊆ A)
    (hd : Disjoint L R) (he : Disjoint S T)
    (size : L.card + T.card = S.card + R.card)
    (shift : disp L R = disp S T)
    (distinct : L = S → R = T → False) : ∃ x ∈ L, x ∈ T := by
  apply not_disjoint_iff.mp
  intro ht
  have sub : L.val + T.val ≤ A.val := by
    change (L.disjUnion T ht).val ≤ A.val
    apply val_le_iff.mpr
    intro x hx
    exact (mem_disjUnion.mp hx).elim (fun k => hL k) (fun k => hT k)
  have incl : ∀ x ∈ S.val + R.val, x ∈ A := by
    intro x hx
    exact (Multiset.mem_add.mp hx).elim (fun k => hS k) (fun k => hR k)
  have eq : S.val + R.val = L.val + T.val := by
    apply subword_eq_of_valid hv sub incl
    · rw [Multiset.card_add, Multiset.card_add]
      exact size.symm
    · rw [Multiset.sum_add, Multiset.sum_add]
      exact (sub_eq_sub_iff_add_eq_add.mp shift).symm
  have ls : L = S := by
    ext x
    constructor
    · intro hx
      have hy : x ∈ S.val + R.val := eq.symm ▸ Multiset.mem_add.mpr (Or.inl hx)
      exact (Multiset.mem_add.mp hy).resolve_right (disjoint_left.mp hd hx)
    · intro hx
      have hy : x ∈ L.val + T.val := eq ▸ Multiset.mem_add.mpr (Or.inl hx)
      exact (Multiset.mem_add.mp hy).resolve_right (disjoint_left.mp he hx)
  rw [ls] at eq
  exact distinct ls (val_inj.mp (add_left_cancel eq))

end
end Research.Modulus.SignedRows
end

section -- FormalCuts.Helpers
namespace FormalCuts

open Finset
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

lemma impossible_twice {w v : Multiset (ZMod M)}
    (hv : Research.Modulus.Valid A) (hc : c ∈ A)
    (hw : Supported A w) (hs : w.Nodup) (hv' : Supported A v)
    (len : w.card = v.card + 2) (eq : w.sum = c + c + v.sum) : False := by
  have hsub : w ≤ A.val := (Multiset.le_iff_subset hs).mpr (fun {_} k => hw _ k)
  have he : wordVal w = wordVal (c ::ₘ c ::ₘ v) := by
    ext
    · simpa only [wordVal,Multiset.sum_cons,← add_assoc] using eq
    · simpa only [wordVal,Multiset.card_cons] using len
  have same := unique_of_valid hv hsub ((hv'.cons hc).cons hc) he
  rw [same] at hs
  exact (Multiset.nodup_cons.mp hs).1 (Multiset.mem_cons_self ..)

end
end FormalCuts
end

section -- FormalRows.Small
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {N : ℕ} [NeZero N] {ι : Type*}
variable {A : Finset (ZMod N)} {s t : Finset ι}
variable {P Q : ι → Finset (ZMod N)} {z : ZMod N}

theorem sum_mass_strip {α : Type*} [DecidableEq α] {U V : ι → Finset α} {X Y : Finset α}
    (hx : ∀ i ∈ s, X ⊆ U i) (hy : ∀ i ∈ s, Y ⊆ V i) :
    ∑ i ∈ s, mass (U i).card (V i).card =
      mass X.card Y.card * ∑ i ∈ s, mass (U i \ X).card (V i \ Y).card := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [← mass_remove, card_sdiff_of_subset (hx i hi), card_sdiff_of_subset (hy i hi),
    Nat.sub_add_cancel (card_le_card (hx i hi)), Nat.sub_add_cancel (card_le_card (hy i hi))]

end
end Research.Modulus.SignedRows
end

section -- FormalExchange.Arrows
namespace FormalExchange

open Finset FormalCuts FormalLayers
open Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S P Q : Finset (ZMod M)} {b a u c v : ZMod M}

lemma mem_domain : b ∈ domain A c ↔ b ∈ A ∧ step c b ∈ A := mem_filter

lemma step_inj (board : Board A) (hb : b ∈ A) (ha : a ∈ A)
    (e : step c b = step c a) : b = a :=
  board.double b hb a ha (sub_left_inj.mp e)

lemma center_out (board : Board A) (hb : b ∈ A) (ha : a ∈ A) (hne : a ≠ b) :
    center b a ∉ A := by
  intro hc
  have eq : b - a = center b a - b := by unfold center; abel
  have neq : center b a ≠ b := by
    intro same
    rw [same,sub_self] at eq
    exact hne (sub_eq_zero.mp eq).symm
  exact hne (board.difference hb ha hc hb hne.symm neq eq).2

lemma center_outside (board : Board A) (h : 2 ≤ (domain A c).card) : c ∉ A := by
  by_contra hc
  have sub : domain A c ⊆ {c} := by
    intro b hb
    obtain ⟨hb,ha⟩ := mem_domain.mp hb
    by_cases h : step c b = b
    · exact mem_singleton.mpr (by unfold step at h; linear_combination h)
    · exact (center_out board hb ha h (by rwa [center_step])).elim
  have k := card_le_card sub
  simp at k
  omega

end
end FormalExchange
end

section -- FormalReduction.Affine
namespace Research.Modulus
open Finset

variable {N m : ℕ} {A B C : Finset (ZMod N)}

theorem affine_injective {u : ZMod N} (hu : IsUnit u) (v : ZMod N) :
    Function.Injective (fun x => u*x+v) := by
  intro x y he
  exact hu.mul_right_injective (add_right_cancel he)

theorem AffineEquivalent.card_eq (ab : AffineEquivalent A B) : A.card = B.card := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  exact (card_image_of_injective _ (affine_injective hu v)).symm

theorem AffineEquivalent.valid (ab : AffineEquivalent A B) (hv : Valid A) : Valid B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  have inj := (affine_injective hu v).injOn (s := (A : Set _))
  intro f length weight y hy
  rw [card_image_of_injOn inj, sum_image inj] at length
  rw [sum_image inj, sum_image inj] at weight
  let g := fun x => f (u*x+v)
  change ∑ x ∈ A, g x = A.card at length
  have term (x : ZMod N) : g x • (u*x+v) = u*(g x • x) + g x • v := by
    simp only [nsmul_eq_mul]
    ring
  change (∑ x ∈ A, g x • (u*x+v)) = ∑ x ∈ A, (u*x+v) at weight
  simp only [term, sum_add_distrib, ← mul_sum, ← sum_smul, length, sum_const] at weight
  rw [← Finset.mul_sum A (fun x => x) u] at weight
  have same := hu.mul_right_injective (add_right_cancel weight)
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  exact hv g length same x hx

theorem AffineEquivalent.doubleInj (ab : AffineEquivalent A B) (h : DoubleInj A) :
    DoubleInj B := by
  obtain ⟨u,v,hu,rfl⟩ := ab
  intro a ha b hb he
  obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hb
  have eq : u*(x+x) = u*(y+y) := by
    change u*x+v+(u*x+v) = u*y+v+(u*y+v) at he
    linear_combination he
  rw [h hx hy (hu.mul_right_injective eq)]

end Research.Modulus
end

section -- FormalCenters.Basic
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

lemma shift_equiv (A : Finset (ZMod M)) (c : ZMod M) : AffineEquivalent A (shift A c) :=
  ⟨1,-c,isUnit_one,by simp [shift,sub_eq_add_neg]⟩

lemma shift_board (board : Board A) (c : ZMod M) : Board (shift A c) := by
  have he := shift_equiv A c
  have hd : DoubleInj A := fun _ hx _ hy e => board.double _ hx _ hy e
  exact ⟨he.valid board.valid,fun _ hx _ hy e => he.doubleInj hd hx hy e⟩

@[simp] lemma shift_size (A : Finset (ZMod M)) (c : ZMod M) : (shift A c).card = A.card :=
  (shift_equiv A c).card_eq.symm

@[simp] lemma mem_shift : x ∈ shift A c ↔ x+c ∈ A := by
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    simpa using hy
  · intro h
    exact mem_image.mpr ⟨_,h,add_sub_cancel_right ..⟩

@[simp] lemma sub_mem_shift : x-c ∈ shift A c ↔ x ∈ A := by simp

lemma shift_step (b a c : ZMod M) : step (b-c) (a-c) = step b a - c := by
  unfold step; abel

lemma shift_domain (A : Finset (ZMod M)) (b c : ZMod M) :
    domain (shift A c) (b-c) = shift (domain A b) c := by
  ext x
  rw [mem_domain,mem_shift,mem_shift,mem_shift,mem_domain]
  rw [show step (b-c) x + c = step b (x+c) by unfold step; abel]

lemma shift_domain_zero (A : Finset (ZMod M)) (c : ZMod M) :
    domain (shift A c) 0 = shift (domain A c) c := by simpa using shift_domain A c c

def outputs (A : Finset (ZMod M)) (c : ZMod M) := (domain A c).image (step c)

lemma mem_starts : b ∈ starts A c ↔ b ∈ domain A c ∧ step c b ∈ domain A c := mem_filter

lemma shift_starts (A : Finset (ZMod M)) (b c : ZMod M) :
    starts (shift A c) (b-c) = shift (starts A b) c := by
  ext x
  rw [mem_starts,shift_domain,mem_shift,mem_shift,mem_shift,mem_starts]
  rw [show step (b-c) x + c = step b (x+c) by unfold step; abel]

lemma shift_starts_zero (A : Finset (ZMod M)) (c : ZMod M) :
    starts (shift A c) 0 = shift (starts A c) c := by simpa using shift_starts A c c

lemma outputs_sub (A : Finset (ZMod M)) (c : ZMod M) : outputs A c ⊆ A := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact (mem_domain.mp hy).2

lemma outputs_card (board : Board A) (c : ZMod M) : (outputs A c).card = (domain A c).card :=
  card_image_of_injOn (fun _ hx _ hy e => step_inj board (mem_domain.mp hx).1 ((mem_domain.mp hy).1) e)

lemma ends_card (board : Board A) (c : ZMod M) : (ends A c).card = (starts A c).card :=
  card_image_of_injOn fun _ hx _ hy e => step_inj board
    (mem_domain.mp (mem_starts.mp hx).1).1 (mem_domain.mp (mem_starts.mp hy).1).1 e

lemma ends_eq (A : Finset (ZMod M)) (c : ZMod M) :
    ends A c = domain A c ∩ outputs A c := by
  ext x
  constructor
  · intro h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    obtain ⟨hy,hx⟩ := mem_starts.mp hy
    exact mem_inter.mpr ⟨hx,mem_image.mpr ⟨y,hy,rfl⟩⟩
  · intro h
    obtain ⟨hd,ho⟩ := mem_inter.mp h
    obtain ⟨y,hy,rfl⟩ := mem_image.mp ho
    exact mem_image.mpr ⟨y,mem_starts.mpr ⟨hy,hd⟩,rfl⟩

lemma Short.disjoint (h : Short A c) : Disjoint (starts A c) (ends A c) := by
  refine disjoint_left.mpr ?_
  intro x hs he
  obtain ⟨y,hy,rfl⟩ := mem_image.mp he
  obtain ⟨hy,hx⟩ := mem_starts.mp hy
  exact h y hy hx (mem_starts.mp hs).2

lemma Short.isolated_count (board : Board A) (h : Short A c) :
    (isolated A c).card + 2*(starts A c).card = (domain A c).card := by
  have sub : starts A c ∪ ends A c ⊆ domain A c := by
    rw [ends_eq]
    exact union_subset (filter_subset ..) inter_subset_left
  rw [isolated,two_mul]
  have eq := card_sdiff_add_card_eq_card sub
  rw [card_union_of_disjoint h.disjoint,ends_card board c] at eq
  exact eq

lemma Short.translate (h : Short A c) : Short (shift A c) 0 := by
  rw [← show c-c = 0 by abel]
  intro x
  obtain ⟨y,rfl⟩ : ∃ y, x = y-c := ⟨x+c,(add_sub_cancel_right ..).symm⟩
  simpa only [shift_domain,shift_step,sub_mem_shift] using h y

end
end FormalCenters
end

section -- FormalCenters.Splits
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {w v : Multiset (ZMod M)} {r s : ℕ}

def Capacity (A : Finset (ZMod M)) (c : ZMod M) (w : Multiset (ZMod M)) (r : ℕ) : Prop :=
  ∀ j ≤ r, ∃ v, Supported A v ∧ v.card = w.card + j ∧ v.sum = w.sum + j • c ∧
    (0 < j → ¬ v.Nodup)

lemma cap_zero (hw : Supported A w) (c : ZMod M) : Capacity A c w 0 := by
  intro j hj
  have : j = 0 := by omega
  subst j
  exact ⟨w,hw,by simp,by simp,by simp⟩

lemma cap_empty (A : Finset (ZMod M)) (c : ZMod M) : Capacity A c 0 0 :=
  cap_zero (by intro x hx; simp at hx) c

lemma Capacity.add (h : Capacity A c w r) (g : Capacity A c v s) :
    Capacity A c (w+v) (r+s) := by
  intro j hj
  let i := min j r
  let k := j-i
  have ki : i + k = j := by dsimp [i,k]; omega
  obtain ⟨u,hu,cu,su,du⟩ := h i (min_le_right ..)
  obtain ⟨t,ht,ct,st,dt⟩ := g k (by dsimp [i,k]; omega)
  refine ⟨u+t,hu.add ht,?_,?_,?_⟩
  · rw [Multiset.card_add,cu,ct,Multiset.card_add]; omega
  · rw [Multiset.sum_add,su,st,Multiset.sum_add,← ki, add_smul]
    abel
  · intro jpos hn
    obtain ⟨nd,nd',_⟩ := Multiset.nodup_add.mp hn
    by_cases h : 0 < i
    · exact du h nd
    · exact dt (by omega) nd'

lemma Capacity.before (hx : x ∈ A) (hy : step c x ∈ A)
    (h : Capacity A c ({x} + {x}) r) : Capacity A c {step c x} (r+1) := by
  intro j hj
  cases j with
  | zero =>
    exact cap_zero (A:=A) (w:={step c x}) (by intro a ha; rwa [Multiset.mem_singleton.mp ha]) c 0 le_rfl
  | succ k =>
    obtain ⟨v,hv,len,sum,rep⟩ := h k (by omega)
    by_cases eq : k = 0
    · subst k
      refine ⟨x ::ₘ x ::ₘ 0,?_,by simp,?_,by simp⟩
      · exact fun a ha => (by simpa using ha : a = x) ▸ hx
      · simp [step]
    · refine ⟨v,hv,?_,?_,fun _ => rep (by omega)⟩
      · simp at len ⊢; omega
      · simp only [Multiset.sum_add, Multiset.sum_singleton] at sum ⊢
        rw [sum,step,succ_nsmul]; abel

lemma cap_single (hx : x ∈ A) (c : ZMod M) : Capacity A c {x} 0 :=
  cap_zero (by intro a ha; rwa [Multiset.mem_singleton.mp ha]) c

lemma cap_step (hx : x ∈ domain A c) : Capacity A c {step c x} 1 := by
  obtain ⟨xA,yA⟩ := mem_domain.mp hx
  exact ((cap_single xA c).add (cap_single xA c)).before xA yA

lemma cap_output (hx : x ∈ outputs A c) : Capacity A c {x} 1 := by
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact cap_step hy

lemma cap_sum (S : Finset (ZMod M)) (f : ZMod M → ℕ)
    (h : ∀ x ∈ S, Capacity A c {x} (f x)) :
    Capacity A c S.val (∑ x ∈ S, f x) := by
  induction S using Finset.induction_on with
  | empty => simpa using cap_empty A c
  | @insert x S hx ih =>
    have g := h x (mem_insert_self ..)
    have k := ih (fun y hy => h y (mem_insert_of_mem hy))
    rw [sum_insert hx,insert_val_of_notMem hx]
    simpa using g.add k

lemma cap_outputs (sub : S ⊆ outputs A c) : Capacity A c S.val S.card := by
  simpa using cap_sum S (fun _ => 1) (fun _ hx => cap_output (sub hx))

lemma Capacity.more (h : Capacity A c v r) (hw : Supported A w) (cover : v ≤ w) :
    Capacity A c w r := by
  have g : Supported A (w-v) := fun _ hx => hw _ (Multiset.mem_of_le (Multiset.sub_le_self ..) hx)
  have f := (cap_zero g c).add h
  rwa [zero_add,tsub_add_cancel_of_le cover] at f

end
end FormalCenters
end

section -- FormalCenters.Cycles
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

lemma impossible_cap {w : Multiset (ZMod M)} {r j : ℕ} (hv : Valid A)
    (h : Capacity A c w r) (pos : 0 < j) (le : j ≤ r)
    (len : w.card + j = A.card) (sum : w.sum + j • c = A.val.sum) : False := by
  obtain ⟨v,hv',kv,sv,dv⟩ := h j le
  have eq := word_eq_of_valid hv hv' (kv.trans len) (sv.trans sum)
  exact dv pos (eq.symm ▸ A.nodup)

end
end FormalCenters
end

section -- FormalCenters.Anchors
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {z : ZMod M}

@[simp] lemma step_zero (b : ZMod M) : step 0 b = 2*b := by simp [step,two_mul]

def LowOutputs (A : Finset (ZMod M)) (g : ZMod M) : Prop :=
  ∃ K : Finset (ZMod M), K ⊆ exterior A g ∧ K ⊆ outputs A 0 ∧ K.card = 6

structure Three (A : Finset (ZMod M)) (g y z : ZMod M) : Prop where
  from_g : g ∈ outputs A 0
  from_y : y ∈ outputs A 0
  from_z : z ∈ outputs A 0
  to_y : 2*y ∈ A
  to_z : 2*z ∈ A
  separate : [g,2*g,y,2*y,z,2*z].Nodup

lemma ext_sub (A : Finset (ZMod M)) (g : ZMod M) : exterior A g ⊆ A :=
  fun _ h => (mem_ext.mp h).2.2

lemma Anchor.first_nonzero (h : Anchor A g) : g ≠ 0 := fun e => h.out (e ▸ h.one)

lemma Anchor.ne (h : Anchor A g) : 2*g ≠ g := by
  intro e
  exact h.first_nonzero (by linear_combination e)

lemma Anchor.ext_size (h : Anchor A g) : (exterior A g).card + 2 = A.card := by
  have p := card_erase_add_one h.one
  have q := card_erase_add_one (mem_erase.mpr ⟨h.ne,h.two⟩)
  unfold exterior
  omega

lemma Anchor.ext_sum (h : Anchor A g) : (exterior A g).val.sum + 3*g = A.val.sum := by
  have p := add_sum_erase A id h.one
  have q := add_sum_erase (A.erase g) id (mem_erase.mpr ⟨h.ne,h.two⟩)
  simp only [id_eq] at p q
  rw [exterior,val_sum_id,val_sum_id]
  linear_combination q + p

lemma fourth_injective (board : Board A) {x y : ZMod M}
    (hx : x ∈ domain A 0) (hy : y ∈ domain A 0) (h : 4*x = 4*y) : x = y := by
  have e : step 0 x = step 0 y := by
    refine board.double _ (mem_domain.mp hx).2 _ (mem_domain.mp hy).2 ?_
    rw [step_zero,step_zero]
    linear_combination h
  exact step_inj board (mem_domain.mp hx).1 (mem_domain.mp hy).1 e

lemma good_terminal (board : Board A) (out : (0 : ZMod M) ∉ A)
    (cand : K ⊆ domain A 0) (terminal : ∀ x ∈ K, step 0 x ∉ domain A 0)
    (size : 2 ≤ K.card) : ∃ g ∈ K, Anchor A g := by
  obtain ⟨x,hx,y,hy,ne⟩ := one_lt_card.mp size
  have w : ∃ g ∈ K, 4*g ≠ 0 := by
    by_cases h : 4*x = 0
    · exact ⟨y,hy,fun l => ne (fourth_injective board (cand hx) (cand hy) (h.trans l.symm))⟩
    · exact ⟨x,hx,h⟩
  obtain ⟨g,hg,nz⟩ := w
  obtain ⟨gA,g2⟩ := mem_domain.mp (cand hg)
  refine ⟨g,hg,out,gA,by simpa using g2,?_,nz⟩
  intro g4
  apply terminal g hg
  refine mem_domain.mpr ⟨g2,?_⟩
  rwa [step_zero,step_zero,show 2*(2*g) = 4*g by ring]

lemma terminal_ends (h : Short A 0) : ∀ x ∈ ends A 0, step 0 x ∉ domain A 0 := by
  intro x hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
  exact h y (mem_starts.mp hy).1 (mem_starts.mp hy).2

lemma ends_domain (A : Finset (ZMod M)) : ends A 0 ⊆ domain A 0 := by
  rw [ends_eq]
  exact inter_subset_left

lemma low_isolated (board : Board A) (size : 7 ≤ (domain A 0).card)
    (hg : g ∈ isolated A 0) : LowOutputs A g := by
  obtain ⟨hd,hno⟩ := mem_sdiff.mp hg
  have gn : g ∉ outputs A 0 := fun h =>
    hno (mem_union_right _ (by rw [ends_eq]; exact mem_inter.mpr ⟨hd,h⟩))
  have sub : (outputs A 0).erase (2*g) ⊆ exterior A g := by
    intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp hx
    exact mem_ext.mpr ⟨ne,fun e => gn (e ▸ hx),outputs_sub A 0 hx⟩
  have k := card_erase_add_one (a:=2*g) (s:=outputs A 0)
    (by exact mem_image.mpr ⟨g,hd,step_zero g⟩)
  rw [outputs_card board] at k
  obtain ⟨K,hK,eq⟩ := exists_subset_card_eq
    (show 6 ≤ ((outputs A 0).erase (2*g)).card by omega)
  exact ⟨K,hK.trans sub,hK.trans (erase_subset ..),eq⟩

lemma three_ends (board : Board A) (h : Short A 0)
    (hg : g ∈ ends A 0) (hy : y ∈ ends A 0) (hz : z ∈ ends A 0)
    (gy : g ≠ y) (gz : g ≠ z) (yz : y ≠ z) :
    Three A g y z := by
  have e := ends_domain A
  have steps (x : ZMod M) (hx : x ∈ ends A 0) : 2*x ∈ A :=
    by simpa using (mem_domain.mp (e hx)).2
  have outs : ends A 0 ⊆ outputs A 0 := by rw [ends_eq]; exact inter_subset_right
  have cross (u v : ZMod M) (hu : u ∈ ends A 0) (hv : v ∈ ends A 0) : u ≠ 2*v := by
    intro he
    exact terminal_ends h v hv (by rw [step_zero,← he]; exact e hu)
  have both (u v : ZMod M) (hu : u ∈ ends A 0) (hv : v ∈ ends A 0) (ne : u ≠ v) :
      2*u ≠ 2*v := by
    intro he
    exact ne (step_inj board (mem_domain.mp (e hu)).1 (mem_domain.mp (e hv)).1
      (by rw [step_zero,step_zero,he] : step 0 u = step 0 v))
  exact ⟨outs hg,outs hy,outs hz,steps y hy,steps z hz,
    by simp [gy,gz,yz,cross _ _ hg hg,cross _ _ hg hy,cross _ _ hg hz,
      cross _ _ hy hy,cross _ _ hy hz,cross _ _ hz hz,
      (cross _ _ hy hg).symm,(cross _ _ hz hg).symm,(cross _ _ hz hy).symm,
      both _ _ hg hy gy,both _ _ hg hz gz,both _ _ hy hz yz]⟩

lemma choose_anchor (board : Board A) (h : Short A 0)
    (size : 6 ≤ (domain A 0).card)
    (many : 7 ≤ (domain A 0).card ∨ 3 ≤ (starts A 0).card) :
    ∃ g, Anchor A g ∧ (LowOutputs A g ∨ ∃ y z, Three A g y z) := by
  have out := center_outside board (show 2 ≤ (domain A 0).card by omega)
  by_cases large : 3 ≤ (starts A 0).card
  · have k : 3 ≤ (ends A 0).card := (ends_card board 0).symm ▸ large
    obtain ⟨g,hg,u⟩ := good_terminal board out (ends_domain A) (terminal_ends h) (by omega)
    have ek := card_erase_add_one hg
    obtain ⟨y,hy,z,hz,ne⟩ := one_lt_card.mp (show 1 < ((ends A 0).erase g).card by omega)
    obtain ⟨gy,hy⟩ := mem_erase.mp hy
    obtain ⟨gz,hz⟩ := mem_erase.mp hz
    exact ⟨g,u,.inr ⟨y,z,three_ends board h hg hy hz gy.symm gz.symm ne⟩⟩
  · have count := h.isolated_count board
    have term (x : ZMod M) (hx : x ∈ isolated A 0) : step 0 x ∉ domain A 0 := by
      obtain ⟨hd,no⟩ := mem_sdiff.mp hx
      exact fun t => no (mem_union_left _ (mem_starts.mpr ⟨hd,t⟩))
    obtain ⟨g,hg,u⟩ := good_terminal (K:=isolated A 0) board out sdiff_subset term (by omega)
    exact ⟨g,u,.inl (low_isolated board (by omega) hg)⟩

end
end FormalCenters
end

section -- FormalReduction.Gaps
namespace Research.Modulus
open Finset

/-- The gap permutation of a finite family of marks. A single
occupied position in a coset contributes the full order of g. -/
theorem gap_permutation {G I : Type*} [AddCommGroup G] [Fintype G] [Fintype I]
    (g : G) (b : I → G) (inj : Function.Injective b) :
    ∃ (f : Equiv.Perm I) (d : I → ℕ),
      (∀ i, 0 < d i) ∧ (∀ i, b (f i) = b i + d i • g) ∧
      (∑ i, d i) ≤ Fintype.card G ∧
      ∀ i j k, 0 < k → b j = b i + k • g → d i ≤ k := by
  classical
  have hits (i : I) : ∃ k : ℕ, 0 < k ∧ ∃ j, b j = b i + k • g :=
    ⟨Fintype.card G,Fintype.card_pos, i,by simp⟩
  let d (i : I) := Nat.find (hits i)
  have pos (i : I) : 0 < d i := (Nat.find_spec (hits i)).1
  have next (i : I) : ∃ j, b j = b i + d i • g := (Nat.find_spec (hits i)).2
  choose f step using next
  have least (i j : I) (k : ℕ) (hk : 0 < k) (e : b j = b i + k • g) : d i ≤ k :=
    Nat.find_min' (hits i) ⟨hk,j,e⟩
  have before (i j : I) (u v : ℕ) (hu : u ≤ d i) (hv : 0 < v)
      (e : b i + u • g = b j + v • g) : u ≤ v := by
    by_contra! h
    have jump : b j = b i + (u-v) • g := by
      apply add_right_cancel (b := v • g)
      rw [← e,add_assoc,← add_nsmul,Nat.sub_add_cancel h.le]
    have := least i j _ (by omega) jump
    omega
  have unique (i j : I) (u v : ℕ) (hu : 0 < u) (hv : 0 < v)
      (hi : u ≤ d i) (hj : v ≤ d j) (e : b i + u • g = b j + v • g) :
      i = j ∧ u = v := by
    have eq := le_antisymm (before i j u v hi hv e) (before j i v u hj hu e.symm)
    rw [eq] at e
    exact ⟨inj (add_right_cancel e),eq⟩
  have fi : Function.Injective f := by
    intro i j h
    exact (unique i j (d i) (d j) (pos i) (pos j) le_rfl le_rfl
      (by rw [← step,← step,h])).1
  let arc (p : Σ i, Fin (d i)) := b p.1 + (p.2.val+1) • g
  have ai : Function.Injective arc := by
    rintro ⟨i,u⟩ ⟨j,v⟩ e
    obtain ⟨rfl,eq⟩ := unique i j (u.val+1) (v.val+1) (by omega) (by omega) u.isLt v.isLt e
    have same : u = v := Fin.ext (Nat.succ.inj eq)
    rw [same]
  have bound := Fintype.card_le_of_injective arc ai
  simp only [Fintype.card_sigma,Fintype.card_fin] at bound
  exact ⟨Equiv.ofBijective f ⟨fi,Finite.injective_iff_surjective.mp fi⟩,d,pos,step,bound,least⟩

variable {N : ℕ} [NeZero N] {A E : Finset (ZMod N)} {g : ZMod N}

/-- The subgroup coordinate is measured after subtracting one g for
every exterior label. -/
def extMark (g : ZMod N) (S : Finset (ZMod N)) : ZMod N := S.val.sum - S.card • g

theorem exterior_mark_injective (hv : Valid A) (hg : g ∈ A)
    (hE : E ⊆ A) (avoid : g ∉ E) :
    Function.Injective (fun S : ↥E.powerset => extMark g S.val) := by
  have sub : E ⊆ A.erase g := by
    intro x hx
    exact mem_erase.mpr ⟨fun h => avoid (h ▸ hx),hE hx⟩
  intro S T e
  apply Subtype.ext
  exact Witness.anchored_sum_injective hv hg (mem_powerset.mpr ((mem_powerset.mp S.prop).trans sub))
    (mem_powerset.mpr ((mem_powerset.mp T.prop).trans sub)) e

/-- The successor permutation of exterior subsets. This applies to
any exterior sub-board avoiding the anchor g, independently of
the remaining core labels. -/
theorem exterior_gaps (hv : Valid A) (hg : g ∈ A) (hE : E ⊆ A) (avoid : g ∉ E) :
    ∃ (f : Equiv.Perm ↥E.powerset) (d : ↥E.powerset → ℕ),
      (∀ S, 0 < d S) ∧ (∀ S, extMark g (f S).val = extMark g S.val + d S • g) ∧
      (∑ S, d S) ≤ N ∧
      ∀ (S T : ↥E.powerset) (k : ℕ), 0 < k →
        extMark g T.val = extMark g S.val + k • g → d S ≤ k := by
  have gaps := gap_permutation g _ (exterior_mark_injective hv hg hE avoid)
  rwa [ZMod.card] at gaps

omit [NeZero N] in
/-- The unadjusted step includes the length gain. -/
theorem extMark_step {S T : Finset (ZMod N)} {k : ℕ}
    (step : extMark g T = extMark g S + k • g) :
    T.val.sum - S.val.sum = ((k : ℤ) + (T.card : ℤ) - (S.card : ℤ)) • g := by
  unfold extMark at step
  rw [sub_smul,add_smul,natCast_zsmul,natCast_zsmul,natCast_zsmul]
  linear_combination step

end Research.Modulus
end

section -- FormalReduction.Payment
namespace Research.Modulus
open Finset

/-- Two equivalent decompositions into core and exterior words
agree in both parts if the first word was squarefree. -/
theorem exterior_word_unique {N : ℕ} {A E : Finset (ZMod N)}
    (hv : Valid A) (hE : E ⊆ A)
    {C D U V : Multiset (ZMod N)}
    (inside : ∀ x ∈ C, x ∈ A) (outside : ∀ x ∈ C, x ∉ E)
    (paid : ∀ x ∈ D, x ∈ C) (old : ∀ x ∈ U, x ∈ E) (new : ∀ x ∈ V, x ∈ E)
    (core : C.Nodup) (sq : U.Nodup)
    (len : D.card + V.card = C.card + U.card)
    (sum : D.sum + V.sum = C.sum + U.sum) : D = C ∧ V = U := by
  have disj : Disjoint C U := Multiset.disjoint_left.mpr fun {x} hx hu => outside x hx (old x hu)
  have sub : C+U ≤ A.val := by
    apply (Multiset.le_iff_subset (Multiset.nodup_add.mpr ⟨core,sq,disj⟩)).mpr
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact inside x h
    · exact hE (old x h)
  have allowed : ∀ x ∈ D+V, x ∈ A := by
    intro x hx
    rcases Multiset.mem_add.mp hx with h | h
    · exact inside x (paid x h)
    · exact hE (new x h)
  have e := subword_eq_of_valid hv sub allowed (by simpa only [Multiset.card_add])
    (by simpa only [Multiset.sum_add])
  have eq := congrArg (fun w : Multiset (ZMod N) => w.filter (· ∈ E)) e
  have notin : ∀ x ∈ D, x ∉ E := fun x hx => outside x (paid x hx)
  simp only [Multiset.filter_add,Multiset.filter_eq_nil.mpr outside,
    Multiset.filter_eq_nil.mpr notin,Multiset.filter_eq_self.mpr old,
    Multiset.filter_eq_self.mpr new,zero_add] at eq
  rw [eq] at e
  exact ⟨add_right_cancel e,eq⟩

namespace Path

variable {N : ℕ} {A E : Finset (ZMod N)} {g : ZMod N}

end Path
end Research.Modulus
end

section -- FormalCenters.Rules
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {T P' Q' : Finset (ZMod M)} {m k n l : ℕ}

lemma Anchor.pay (h : Anchor A g) (hv : Valid A)
    {U V : Multiset (ZMod M)}
    (old : Supported (exterior A g) U) (new : Supported (exterior A g) V)
    (sq : U.Nodup) {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (len : (U.card : ℤ) - V.card = a + b - 2)
    (sum : U.sum - V.sum = (2*a + b - 3) • g) :
    a = 1 ∧ b = 1 ∧ V = U := by
  let C : Multiset (ZMod M) := ↑[g,2*g]
  let D := Multiset.replicate a.toNat (2*g) + Multiset.replicate b.toNat g
  have inside (x : ZMod M) (hx : x ∈ C) : x ∈ A := by
    simp [C] at hx
    rcases hx with rfl | rfl
    · exact h.one
    · exact h.two
  have outside (x : ZMod M) (hx : x ∈ C) : x ∉ exterior A g := by
    simp [C] at hx
    rcases hx with rfl | rfl <;> simp
  have paid (x : ZMod M) (hx : x ∈ D) : x ∈ C := by
    rcases Multiset.mem_add.mp hx with hx|hx <;>
      rw [Multiset.eq_of_mem_replicate hx] <;> simp [C]
  have len' : D.card + V.card = C.card + U.card := by
    simp [C,D]
    omega
  have ds : D.sum = (2*a+b) • g := by
    rw [← Int.toNat_of_nonneg ha,← Int.toNat_of_nonneg hb]
    simp only [D,Multiset.sum_add,Multiset.sum_replicate,zsmul_eq_mul,nsmul_eq_mul,
      Int.cast_add,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast]
    ring
  have cs : C.sum = (3:ℤ) • g := by simp [C,zsmul_eq_mul]; ring
  have sum' : D.sum + V.sum = C.sum + U.sum := by
    rw [ds,cs]
    rw [sub_smul] at sum
    linear_combination -sum
  obtain ⟨eq,same⟩ := exterior_word_unique hv (ext_sub A g) inside outside paid old new
    (by simp [C,h.ne.symm]) sq len' sum'
  have ea := congrArg (Multiset.count (2*g)) eq
  have eb := congrArg (Multiset.count g) eq
  simp [C,D,Multiset.count_replicate,h.ne,h.ne.symm] at ea eb
  exact ⟨by omega,by omega,same⟩

lemma rule_of_gap [NeZero M] (h : Anchor A g) (hv : Valid A)
    (src : S ⊆ exterior A g) (dst : T ⊆ exterior A g)
    (pos : 0 < m) (gap : extMark g T = extMark g S + m • g) :
    2 ≤ m ∧ ∃ k, 2 ≤ k ∧ Rule A g m k S T := by
  have eq := extMark_step gap
  have lower : (T.card : ℤ) - S.card + 2 ≤ m := by
    by_contra! hle
    have e := h.pay hv (Supported.of_sub dst) (Supported.of_sub src) T.nodup
      (a := 1 + (m:ℤ)) (b := 1 + (T.card : ℤ) - S.card - m) (by omega) (by omega)
      (by change (T.card:ℤ) - S.card = _; omega) (by convert eq using 2; omega)
    omega
  have two : 2 ≤ m := by
    by_contra! hm
    have e := h.pay hv (Supported.of_sub src) (Supported.of_sub dst) S.nodup
      (a := 0) (b := 2 + (S.card : ℤ) - T.card) le_rfl (by omega)
      (by change (S.card:ℤ) - T.card = _; omega) (by
        rw [show (2*0 + (2 + (S.card:ℤ) - T.card) - 3) =
          -((m:ℤ) + T.card - S.card) by omega,neg_smul,← eq,neg_sub])
    omega
  refine ⟨two,m + S.card - T.card,by omega,src,dst,by omega,?_⟩
  convert eq using 2
  omega

lemma sum_reduce (S T : Finset (ZMod M)) :
    (T\S).val.sum - (S\T).val.sum = T.val.sum - S.val.sum := by
  have p := sum_sdiff (show T ∩ S ⊆ T from inter_subset_left) (f:=id)
  have q := sum_sdiff (show S ∩ T ⊆ S from inter_subset_left) (f:=id)
  simp only [sdiff_inter_self_left, id_eq] at p q
  rw [inter_comm] at q
  rw [val_sum_id,val_sum_id,val_sum_id,val_sum_id]
  linear_combination p - q

lemma Rule.reduce (h : Rule A g m k S T) : Rule A g m k (S\T) (T\S) where
  src := sdiff_subset.trans h.src
  dst := sdiff_subset.trans h.dst
  size := by
    have p := card_sdiff_add_card_inter S T
    have q := card_sdiff_add_card_inter T S
    rw [inter_comm] at q
    have := h.size
    omega
  diff := (sum_reduce S T).trans h.diff

lemma Rule.displacement (h : Rule A g m k P Q) :
    disp P Q = -((2*(m:ℤ) - k) • g) := by
  rw [← h.diff,neg_sub]; rfl

lemma Rule.force (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (t : Rule A g n l P' Q')
    (up : m ≤ n + 1) (dn : l ≤ k + 1) (dj : Disjoint P Q') :
    m = n ∧ k = l ∧ Q.val + P'.val = P.val + Q'.val := by
  have sq : (P.val + Q'.val).Nodup := (P.disjUnion Q' dj).nodup
  have o := (Supported.of_sub r.src).add (Supported.of_sub t.dst)
  have f := (Supported.of_sub r.dst).add (Supported.of_sub t.src)
  have s := r.size
  have s' := t.size
  obtain ⟨eq,eq',word⟩ := h.pay hv o f sq
    (a:=1 + (n:ℤ) - m) (b:=1 + (k:ℤ) - l) (by omega) (by omega)
    (by rw [Multiset.card_add,Multiset.card_add]; simp only [← Finset.card_def]; omega)
    (by
      rw [Multiset.sum_add,Multiset.sum_add,
        show 2 * (1 + (n:ℤ) - m) + (1 + (k:ℤ) - l) - 3 =
          (2 * (n:ℤ) - l) - (2 * (m:ℤ) - k) by ring,sub_smul,← r.diff,← t.diff]
      abel)
  exact ⟨by omega,by omega,word⟩

lemma Rule.cross (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (t : Rule A g n l P' Q')
    (dr : Disjoint P Q) (dt : Disjoint P' Q')
    (up : m ≤ n + 1) (dn : l ≤ k + 1)
    (distinct : P = P' → Q = Q' → False) : ∃ x ∈ P, x ∈ Q' := by
  by_contra f
  obtain ⟨rfl,rfl,_⟩ := r.force h hv t up dn (not_not.mp (mt not_disjoint_iff.mp f))
  have s := r.size
  have s' := t.size
  exact f (cross_of_disp hv (r.src.trans (ext_sub A g)) (r.dst.trans (ext_sub A g))
    (t.src.trans (ext_sub A g)) (t.dst.trans (ext_sub A g)) dr dt (by omega)
    (r.displacement.trans t.displacement.symm) distinct)

end
end FormalCenters
end

section -- FormalCenters.Shortfall
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {T L H : Finset (ZMod M)} {m k j u v w : ℕ}

lemma cap_copies (hx : Capacity A c {x} j) (i : ℕ) :
    Capacity A c (Multiset.replicate i x) (i*j) := by
  induction i with
  | zero => simpa using cap_empty A c
  | succ i ih =>
    rw [Multiset.replicate_succ,Nat.succ_mul,add_comm]
    simpa using hx.add ih

lemma Rule.insufficient (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k S T) (pos : 2 ≤ m) (low : 2*m ≤ 3+k)
    (left : Capacity A 0 (exterior A g\S).val u) (right : Capacity A 0 T.val v)
    (extra : Capacity A 0 (Multiset.replicate (3+k-2*m) g) w) :
    u+v+w ≤ m-2 := by
  by_contra! no
  refine impossible_cap hv ((left.add right).add extra) (j:=m-1) (by omega) (by omega) ?_ ?_
  · rw [Multiset.card_add,Multiset.card_add,Multiset.card_replicate,← card_def,← card_def]
    have := r.size
    have := card_sdiff_add_card_eq_card r.src
    have := h.ext_size
    omega
  · have eq : (exterior A g\S).val.sum + S.val.sum = (exterior A g).val.sum :=
      congrArg Prod.fst (val_complement r.src)
    have add : (3+k-2*m) • g = (3-(2*(m:ℤ)-k)) • g := by
      rw [← natCast_zsmul]
      congr 1
      omega
    rw [Multiset.sum_add,Multiset.sum_add,Multiset.sum_replicate,smul_zero,add_zero,add,
      sub_smul,← r.diff,show (3:ℤ) • g = 3*g by simp [zsmul_eq_mul],← h.ext_sum]
    linear_combination eq

lemma Rule.low_six (h : Anchor A g) (hv : Valid A) (r : Rule A g m k S T)
    (pos : 2 ≤ m) (low : 2*m ≤ 3+k)
    (incl : K ⊆ exterior A g) (out : K ⊆ outputs A 0) :
    (K\S).card + (K∩T).card ≤ m-2 := by
  have p := cap_outputs (sdiff_subset.trans out : K\S ⊆ outputs A 0)
  have q := cap_outputs (inter_subset_left.trans out : K∩T ⊆ outputs A 0)
  have left := p.more (Supported.of_sub (sdiff_subset.trans (ext_sub A g) : exterior A g\S ⊆ A))
    (val_le_iff.mpr (sdiff_subset_sdiff incl (Subset.refl S)))
  have right := q.more (Supported.of_sub (r.dst.trans (ext_sub A g))) (val_le_iff.mpr inter_subset_right)
  have e := cap_copies (cap_single h.one 0) (3+k-2*m)
  simpa using r.insufficient h hv pos low left right e

lemma Rule.low_three (h : Anchor A g) (hv : Valid A) (r : Rule A g m k P Q)
    (pos : 2 ≤ m) (low : 2*m ≤ 3+k) (split : g ∈ outputs A 0)
    (lh : Disjoint L H) (l : L ⊆ exterior A g) (z : H ⊆ exterior A g)
    (ones : L ⊆ outputs A 0) (threes : ∀ x ∈ H, Capacity A 0 {x} 3) :
    (L\P).card + 3*(H\P).card + k + 5 ≤ 3*m := by
  have p := cap_outputs (sdiff_subset.trans ones : L\P ⊆ outputs A 0)
  have q : Capacity A 0 (H\P).val ((H\P).card * 3) := by
    simpa using cap_sum (H\P) (fun _ => 3) (fun x hx => threes x (sdiff_subset hx))
  have sub : (L\P).val + (H\P).val ≤ (exterior A g\P).val := by
    have d := lh.mono (show L\P ⊆ L from sdiff_subset) (show H\P ⊆ H from sdiff_subset)
    change ((L\P).disjUnion (H\P) d).val ≤ _
    apply val_le_iff.mpr
    intro x hx
    rcases mem_disjUnion.mp hx with hx | hx
    · exact sdiff_subset_sdiff l (Subset.refl P) hx
    · exact sdiff_subset_sdiff z (Subset.refl P) hx
  have left := (p.add q).more
    (Supported.of_sub (sdiff_subset.trans (ext_sub A g) : exterior A g\P ⊆ A)) sub
  have right := cap_zero (Supported.of_sub (r.dst.trans (ext_sub A g))) 0
  have e := cap_copies (cap_output split) (3+k-2*m)
  have := r.insufficient h hv pos low left right e
  omega

end
end FormalCenters
end

section -- FormalCenters.Carries
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {z : ZMod M}

lemma carried (hy : y ∈ P) : (P.erase y).val.sum + y = P.val.sum := by
  rw [val_sum_id,val_sum_id]
  exact sum_erase_add _ _ hy

lemma no_equal_three (h : Anchor A g) (hv : Valid A)
    (r : Rule A g 3 3 P Q) (dj : Disjoint P Q)
    (hy : y ∈ P) (y2 : 2*y ∈ A) : False := by
  have yA := ext_sub A g (r.src hy)
  have old := ((Supported.of_sub (r.dst.trans (ext_sub A g))).cons yA).cons h.one
  have new := (Supported.of_sub ((erase_subset y P).trans (r.src.trans (ext_sub A g)))).cons y2
  have yn : y ∉ Q := disjoint_left.mp dj hy
  have gn : g ∉ Q := fun gh => anchor_not_ext A g (r.dst gh)
  have gy : g ≠ y := fun e => anchor_not_ext A g (r.src (e.symm ▸ hy))
  refine impossible_twice hv h.two old ?_ new ?_ ?_
  · simp [gy,gn,yn,Q.nodup]
  · have := r.size
    have := card_erase_add_one hy
    simp only [Multiset.card_cons,← card_def]
    omega
  · have diff := r.diff
    norm_num [zsmul_eq_mul, -sum_val] at diff
    simp only [Multiset.sum_cons]
    linear_combination diff - carried hy

lemma no_negative_three (h : Anchor A g) (hv : Valid A)
    (r : Rule A g 3 4 P Q) (dj : Disjoint P Q)
    (hy : y ∈ P) (hz : z ∈ P) (h2 : 2*y ∈ P) (z2 : 2*z ∈ A)
    (sep : [y,z,2*y].Nodup) : False := by
  have yA := ext_sub A g (r.src hy)
  have zA := ext_sub A g (r.src hz)
  have y2 := ext_sub A g (r.src h2)
  have old := (((Supported.of_sub (r.dst.trans (ext_sub A g))).cons y2).cons zA).cons yA
  have sub := (erase_subset z (P.erase y)).trans ((erase_subset y P).trans (r.src.trans (ext_sub A g)))
  have new := ((Supported.of_sub sub).cons h.two).cons z2
  have yn := disjoint_left.mp dj hy
  have zn := disjoint_left.mp dj hz
  have tn := disjoint_left.mp dj h2
  simp only [List.nodup_cons,List.mem_cons,not_or] at sep
  have hz' := mem_erase.mpr ⟨Ne.symm sep.1.1,hz⟩
  refine impossible_twice hv y2 old ?_ new ?_ ?_
  · simp [sep.1.1,sep.1.2.1,sep.2.1.1,yn,zn,tn,Q.nodup]
  · have := r.size
    have := card_erase_add_one hy
    have := card_erase_add_one hz'
    simp only [Multiset.card_cons,← card_def]
    omega
  · have diff := r.diff
    norm_num [zsmul_eq_mul, -sum_val] at diff
    simp only [Multiset.sum_cons]
    linear_combination diff - carried hy - carried hz'

def mids (y z : ZMod M) : Finset (ZMod M) := {y,z}
def tips (y z : ZMod M) : Finset (ZMod M) := {2*y,2*z}
def otherFour (y z : ZMod M) := mids y z ∪ tips y z

structure Branches (A : Finset (ZMod M)) (g y z : ZMod M) : Prop where
  separated : Disjoint (mids y z) (tips y z)
  mid_ext : mids y z ⊆ exterior A g
  tip_ext : tips y z ⊆ exterior A g
  low : mids y z ⊆ outputs A 0
  high : ∀ x ∈ tips y z, Capacity A 0 {x} 3
  step_in : ∀ x ∈ mids y z, 2*x ∈ A
  mid_card : (mids y z).card = 2
  tip_card : (tips y z).card = 2
  distinct : [y,z,2*y].Nodup

lemma Three.branches (t : Three A g y z) : Branches A g y z := by
  have yA := outputs_sub A 0 t.from_y
  have zA := outputs_sub A 0 t.from_z
  have m := t.separate
  simp only [List.nodup_cons,List.mem_cons,not_or] at m
  obtain ⟨⟨_,gy,gy',gz,gz',_⟩,⟨dy,dy',dz,dz',_⟩,⟨yy',yz,yz',_⟩,⟨uy,uv,_⟩,⟨zz',_⟩,_⟩ := m
  refine ⟨by simp [mids,tips,Ne.symm yy',Ne.symm yz',uy,Ne.symm zz'],?_,?_,?_,?_,?_,
    by simp [mids,yz],by simp [tips,uv],by simp [yz,yy',Ne.symm uy]⟩
  · exact insert_subset (mem_ext.mpr ⟨Ne.symm dy,Ne.symm gy,yA⟩)
      (singleton_subset_iff.mpr (mem_ext.mpr ⟨Ne.symm dz,Ne.symm gz,zA⟩))
  · exact insert_subset (mem_ext.mpr ⟨Ne.symm dy',Ne.symm gy',t.to_y⟩)
      (singleton_subset_iff.mpr (mem_ext.mpr ⟨Ne.symm dz',Ne.symm gz',t.to_z⟩))
  · exact insert_subset t.from_y (singleton_subset_iff.mpr t.from_z)
  · intro x hx
    simp only [tips,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · simpa using ((cap_output t.from_y).add (cap_output t.from_y)).before yA
        (by simpa using t.to_y)
    · simpa using ((cap_output t.from_z).add (cap_output t.from_z)).before zA
        (by simpa using t.to_z)
  · intro x hx
    simp only [mids,mem_insert,mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact t.to_y
    · exact t.to_z

lemma Branches.four (b : Branches A g y z) : (otherFour y z).card = 4 := by
  rw [otherFour,card_union_of_disjoint b.separated,b.mid_card,b.tip_card]

end
end FormalCenters
end

section -- FormalCenters.Negative
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {m k : ℕ} {z : ZMod M}

lemma Three.mid_hit (t : Three A g y z) (le : (mids y z\P).card ≤ 1) :
    ∃ x ∈ mids y z, x ∈ P := by
  have := card_sdiff_add_card_inter (mids y z) P
  rw [t.branches.mid_card] at this
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (mids y z ∩ P).card by omega)
  exact ⟨x,mem_inter.mp hx⟩

lemma Three.score (t : Three A g y z) (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (pos : 2 ≤ m) (low : 2*m ≤ 3+k) :
    (mids y z\P).card + 3*(tips y z\P).card + k + 5 ≤ 3*m := by
  have b := t.branches
  exact r.low_three h hv pos low t.from_g b.separated b.mid_ext b.tip_ext b.low b.high

lemma Three.restrict (t : Three A g y z) (h : Anchor A g) (hv : Valid A)
    (r : Rule A g m k P Q) (dj : Disjoint P Q)
    (pos : 2 ≤ m) (big : 2 ≤ k) (short : m ≤ 4) (low : 2*m ≤ 3+k) :
    m = 4 ∧ 5 ≤ k ∧ k ≤ 7 := by
  have sc := t.score h hv r pos low
  by_cases four : m = 4
  · omega
  have three : m = 3 := by omega
  subst m
  have alt : k = 3 ∨ k = 4 := by omega
  exfalso
  rcases alt with rfl | rfl
  · obtain ⟨x,hx,xp⟩ := t.mid_hit (P:=P) (by omega)
    exact no_equal_three h hv r dj xp (t.branches.step_in x hx)
  · have ml : mids y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    have tl : tips y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
    exact no_negative_three (y:=y) (z:=z) h hv r dj (ml (by simp [mids])) (ml (by simp [mids]))
      (tl (by simp [tips])) t.to_z t.branches.distinct

lemma Three.strip_two (t : Three A g y z) (h : Anchor A g) (hv : Valid A)
    (r : Rule A g 4 k P Q) (lo : 5 ≤ k) (hi : k ≤ 6) :
    tips y z ⊆ P ∧ 1 ≤ (P\tips y z).card + Q.card := by
  have sc := t.score h hv r (by decide) (by omega)
  have incl : tips y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  refine ⟨incl,?_⟩
  by_cases six : k = 6
  · obtain ⟨x,hx,xp⟩ := t.mid_hit (P:=P) (by omega)
    have one := card_pos.mpr (show (P\tips y z).Nonempty from
      ⟨x,mem_sdiff.mpr ⟨xp,disjoint_left.mp t.branches.separated hx⟩⟩)
    omega
  · have sz := r.size
    have := card_le_card incl
    rw [t.branches.tip_card] at this
    omega

lemma Three.strip_four (t : Three A g y z) (h : Anchor A g) (hv : Valid A)
    (r : Rule A g 4 7 P Q) :
    otherFour y z ⊆ P ∧ 1 ≤ (P\otherFour y z).card + Q.card := by
  have sc := t.score h hv r (by decide) (by decide)
  have ml : mids y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have tl : tips y z ⊆ P := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega))
  have incl : otherFour y z ⊆ P := union_subset ml tl
  have := card_le_card incl
  rw [t.branches.four] at this
  have sz := r.size
  exact ⟨incl,by omega⟩

end
end FormalCenters
end

section -- FormalCenters.Measures
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

abbrev Mask (E : Finset (ZMod M)) := ↥E.powerset
variable {T : Finset (ZMod M)} {s t : Finset (Inventory M)}
variable {i : Inventory M} {w : Inventory M → ℚ}

lemma cube_size (E : Finset (ZMod M)) : (Fintype.card (Mask E) : ℚ) = 2^E.card := by
  rw [Fintype.card_coe,card_powerset]
  norm_cast

lemma sum_masks (E : Finset (ZMod M)) (f : Finset (ZMod M) → ℚ) :
    (∑ S : Mask E, f S.val) = ∑ S ∈ E.powerset, f S := by
  rw [univ_eq_attach, sum_attach]

def prescribed (P Q S : Finset (ZMod M)) : ℚ := if P ⊆ S ∧ Disjoint S Q then 1 else 0

lemma prescribed_nonneg (P Q S : Finset (ZMod M)) : 0 ≤ prescribed P Q S := by
  unfold prescribed; split <;> norm_num

lemma sum_prescribed (hp : P ⊆ E) (hq : Q ⊆ E) (dj : Disjoint P Q) :
    (∑ S : Mask E, prescribed P Q S.val) = mass P.card Q.card * 2^E.card := by
  have le := card_le_card (union_subset hp hq)
  rw [card_union_of_disjoint dj] at le
  have eq : (∑ S ∈ E.powerset, prescribed P Q S) = ((cylinder E P Q).card : ℚ) := by
    unfold prescribed cylinder
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [sum_masks E (prescribed P Q),eq,cylinder_card hp hq dj,mass]
  push_cast
  have pw := pow_add (2:ℚ) (P.card+Q.card) (E.card-(P.card+Q.card))
  rw [Nat.add_sub_of_le le] at pw
  rw [pw]
  field_simp

def cover (s : Finset (Inventory M)) (w : Inventory M → ℚ) (S : Finset (ZMod M)) :=
  ∑ i ∈ s, w i * prescribed i.1 i.2 S

lemma sum_cover (rows : Rows E s Prod.fst Prod.snd) (w : Inventory M → ℚ) :
    (∑ S : Mask E, cover s w S.val) = measure s w * 2^E.card := by
  unfold cover measure
  rw [sum_comm,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [← mul_sum,sum_prescribed (rows.pos i hi) (rows.neg i hi) (rows.disj i hi),mul_assoc]

lemma cover_nonneg (s : Finset (Inventory M)) (S : Finset (ZMod M))
    (pos : ∀ i, 0 ≤ w i) : 0 ≤ cover s w S :=
  sum_nonneg fun i _ => mul_nonneg (pos i) (prescribed_nonneg ..)

lemma cover_low (pos : ∀ i, 0 ≤ w i) (hit : i ∈ s) (src : i.1 ⊆ S) (dst : Disjoint S i.2) :
    w i ≤ cover s w S := by
  have h : w i * prescribed i.1 i.2 S = w i := by simp [prescribed,src,dst]
  exact h ▸ (single_le_sum (f:=fun i => w i * prescribed i.1 i.2 S)
    (fun j _ => mul_nonneg (pos j) (prescribed_nonneg ..)) hit)

lemma cover_rule (pos : ∀ i, 0 ≤ w i) (hit : (S\T,T\S) ∈ s) :
    w (S\T,T\S) ≤ cover s w S :=
  cover_low pos hit sdiff_subset (disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h)

abbrev unitWt (M : ℕ) : Inventory M → ℚ := fun _ => 1

lemma unitWt_pos (i : Inventory M) : 0 ≤ unitWt M i := zero_le_one

lemma measure_unit (s : Finset (Inventory M)) :
    measure s (unitWt M) = ∑ i ∈ s, mass i.1.card i.2.card := by
  simp [measure,unitWt]

end
end FormalCenters
end

section -- FormalCenters.Toll
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

def toll (K S : Finset (ZMod M)) : ℚ :=
  3/2 * prescribed ∅ K S + ∑ x ∈ K, 1/2 * prescribed {x} (K.erase x) S

lemma toll_nonneg (K S : Finset (ZMod M)) : 0 ≤ toll K S :=
  add_nonneg (mul_nonneg (by norm_num) (prescribed_nonneg ..))
    (sum_nonneg fun _ _ => mul_nonneg (by norm_num) (prescribed_nonneg ..))

lemma toll_lower (K S : Finset (ZMod M)) :
    3/2 - ((K ∩ S).card : ℚ) ≤ toll K S := by
  by_cases many : 2 ≤ (K ∩ S).card
  · have h : (2:ℚ) ≤ (K ∩ S).card := by exact_mod_cast many
    linarith [toll_nonneg K S]
  have pos (x : ZMod M) (_ : x ∈ K) : 0 ≤ 1/2 * prescribed {x} (K.erase x) S :=
    mul_nonneg (by norm_num) (prescribed_nonneg ..)
  unfold toll
  by_cases dj : Disjoint S K
  · have e : prescribed ∅ K S = 1 := by simp [prescribed,dj]
    rw [e]
    linarith [sum_nonneg pos, Nat.cast_nonneg (α:=ℚ) (K ∩ S).card]
  obtain ⟨x,hx,hk⟩ := not_disjoint_iff.mp dj
  have one : (K ∩ S).card = 1 := by
    have := card_pos.mpr (show (K ∩ S).Nonempty from ⟨x,mem_inter.mpr ⟨hk,hx⟩⟩)
    omega
  have dj' : Disjoint S (K.erase x) := by
    apply disjoint_left.mpr
    intro y hy he
    obtain ⟨ne,hK⟩ := mem_erase.mp he
    have := one_lt_card.mpr
      (show ∃ a ∈ K ∩ S, ∃ b ∈ K ∩ S, a ≠ b from
        ⟨y,mem_inter.mpr ⟨hK,hy⟩,x,mem_inter.mpr ⟨hk,hx⟩,ne⟩)
    omega
  have b := single_le_sum pos hk
  have e : prescribed {x} (K.erase x) S = 1 := by simp [prescribed,hx,dj']
  rw [e] at b
  rw [one,Nat.cast_one]
  linarith [prescribed_nonneg ∅ K S]

lemma sum_toll (sub : K ⊆ E) (size : K.card = 6) :
    (∑ S : Mask E, toll K S.val) = 9/128 * 2^E.card := by
  unfold toll
  rw [sum_add_distrib,← mul_sum,sum_prescribed (empty_subset _) sub (by simp),sum_comm]
  have each (x : ZMod M) (hx : x ∈ K) :
      (∑ S : Mask E, 1/2 * prescribed {x} (K.erase x) S.val) = 1/128 * 2^E.card := by
    have sz := card_erase_add_one hx
    rw [← mul_sum,sum_prescribed (singleton_subset_iff.mpr (sub hx))
      ((erase_subset x K).trans sub) (by simp),show (K.erase x).card = 5 by omega]
    norm_num [mass]
    ring
  rw [sum_congr rfl each,sum_const,nsmul_eq_mul,size]
  norm_num [mass]
  ring

def flipMask (E : Finset (ZMod M)) (S : Mask E) : Mask E :=
  ⟨E\S.val,mem_powerset.mpr sdiff_subset⟩

lemma flip_flip (E : Finset (ZMod M)) (S : Mask E) :
    flipMask E (flipMask E S) = S := by
  apply Subtype.ext
  change E\(E\S.val) = S.val
  ext x
  rw [mem_sdiff,mem_sdiff]
  exact ⟨fun h => Classical.byContradiction fun hn => h.2 ⟨h.1,hn⟩,fun h => ⟨mem_powerset.mp S.prop h,fun a => a.2 h⟩⟩

def complementPerm (E : Finset (ZMod M)) : Equiv.Perm (Mask E) :=
  ⟨flipMask E,flipMask E,flip_flip E,flip_flip E⟩

lemma endpoints_toll (sub : K ⊆ E) (size : K.card = 6) (f : Equiv.Perm (Mask E)) :
    (∑ S : Mask E, (toll K (E\S.val) + toll K (f S).val)) = 9/64 * 2^E.card := by
  change (∑ S, (toll K (complementPerm E S).val + toll K (f S).val)) = _
  rw [sum_add_distrib,Equiv.sum_comp (complementPerm E) (fun S => toll K S.val),
    Equiv.sum_comp f (fun S => toll K S.val),sum_toll sub size]
  ring

end
end FormalCenters
end

section -- FormalRows.Support
namespace Research.Modulus.SignedRows
open Finset
noncomputable section

variable {α ι : Type*} {s : Finset ι} {P Q : ι → Finset α} {i j : ι}

theorem Crossing.pin [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) {X Y : Finset α}
    (hx : ∀ i ∈ s, X ⊆ P i) (hy : ∀ i ∈ s, Y ⊆ Q i) :
    Crossing s (fun i => P i \ X) (fun i => Q i \ Y) := by
  intro i hi j hj ne
  obtain ⟨x,a,b⟩ := h i hi j hj ne
  exact ⟨x,mem_sdiff.mpr ⟨a,fun e => disjoint_right.mp (hd j hj) b (hx j hj e)⟩,
    mem_sdiff.mpr ⟨b,fun e => disjoint_left.mp (hd i hi) a (hy i hi e)⟩⟩

theorem Crossing.pin_pos (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i)) {X : Finset α}
    (hx : ∀ i ∈ s, X ⊆ P i) [DecidableEq α] :
    Crossing s (fun i => P i \ X) Q := by
  simpa using h.pin hd hx (Y:=∅) (fun _ _ => empty_subset _)

theorem Crossing.support_one [Fintype α] [DecidableEq α] (h : Crossing s P Q)
    (hd : ∀ i ∈ s, Disjoint (P i) (Q i))
    (big : ∀ i ∈ s, 1 ≤ (P i).card + (Q i).card) : total s P Q ≤ 1/2 :=
  mass_bound hd h (by norm_num) (fun i hi => ratio_one (big i hi))

end
end Research.Modulus.SignedRows
end

section -- FormalCenters.Family
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {tags : Tags} {i : Inventory M} {m k : ℕ} {T : Finset (ZMod M)}

lemma mem_family :
    i ∈ family A g tags ↔ Disjoint i.1 i.2 ∧ ∃ m k, tags m k ∧ Rule A g m k i.1 i.2 := by
  refine ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨?_,h⟩⟩
  obtain ⟨_,m,k,_,r⟩ := h
  exact mem_product.mpr ⟨mem_powerset.mpr r.src,mem_powerset.mpr r.dst⟩

lemma Rule.member (r : Rule A g m k S T) (type : tags m k) :
    (S\T,T\S) ∈ family A g tags := by
  refine mem_family.mpr ⟨?_,m,k,type,r.reduce⟩
  exact disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h).2 (mem_sdiff.mp h').1

lemma family_rows (A : Finset (ZMod M)) (g : ZMod M) (tags : Tags) :
    Rows (exterior A g) (family A g tags) Prod.fst Prod.snd where
  pos i hi := by obtain ⟨_,m,k,_,r⟩ := mem_family.mp hi; exact r.src
  neg i hi := by obtain ⟨_,m,k,_,r⟩ := mem_family.mp hi; exact r.dst
  disj _ hi := (mem_family.mp hi).1
  inj _ _ _ _ p q := Prod.ext p q

lemma rows_A (A : Finset (ZMod M)) (g : ZMod M) (tags : Tags) :
    Rows A (family A g tags) Prod.fst Prod.snd where
  pos _ hi := ((family_rows A g tags).pos _ hi).trans (ext_sub A g)
  neg _ hi := ((family_rows A g tags).neg _ hi).trans (ext_sub A g)
  disj := (family_rows A g tags).disj
  inj _ _ _ _ p q := Prod.ext p q

lemma family_cross (h : Anchor A g) (hv : Valid A)
    (close : ∀ m k n l, tags m k → tags n l → m ≤ n + 1 ∧ l ≤ k + 1) :
    Crossing (family A g tags) Prod.fst Prod.snd := by
  intro i hi j hj ne
  obtain ⟨di,m,k,ti,r⟩ := mem_family.mp hi
  obtain ⟨dj,n,l,tj,t⟩ := mem_family.mp hj
  obtain ⟨up,dn⟩ := close m k n l ti tj
  exact r.cross h hv t di dj up dn (fun a b => ne (Prod.ext a b))

lemma family_strip [NeZero M] (h : Anchor A g) (hv : Valid A)
    (close : ∀ m k n l, tags m k → tags n l → m ≤ n + 1 ∧ l ≤ k + 1)
    (forced : ∀ i ∈ family A g tags, K ⊆ i.1 ∧ 1 ≤ (i.1\K).card + i.2.card) :
    measure (family A g tags) (unitWt M) ≤ mass K.card 0 * (1/2) := by
  have hc := family_cross h hv close
  have hd := (family_rows A g tags).disj
  have hx (i : Inventory M) (hi : i ∈ family A g tags) := (forced i hi).1
  have hy (i : Inventory M) (_ : i ∈ family A g tags) := empty_subset i.2
  rw [measure_unit,sum_mass_strip (U:=Prod.fst) (V:=Prod.snd) hx hy,card_empty]
  apply mul_le_mul_of_nonneg_left _ (mass_pos _ _).le
  simp only [sdiff_empty]
  exact (hc.pin_pos hd hx).support_one
    (fun i hi => (hd i hi).mono_left sdiff_subset) (fun i hi => (forced i hi).2)

lemma mem_band :
    i ∈ family A g (band m k) ↔ Disjoint i.1 i.2 ∧ Rule A g m k i.1 i.2 := by
  rw [mem_family]
  unfold band
  simp

end
end FormalCenters
end

section -- FormalCenters.Budget
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

def Budget (A : Finset (ZMod M)) (g : ZMod M) (f : Equiv.Perm (Mask (exterior A g)))
    (tags : Tags) (q : ℚ) : Prop :=
  ∃ F : Mask (exterior A g) → ℚ,
    (∀ S, 0 ≤ F S) ∧ (∑ S, F S) ≤ q * 2^(exterior A g).card ∧
    ∀ S m k, Rule A g m k S.val (f S).val → 2 ≤ m → 2 ≤ k → m ≤ 4 → tags m k →
      5 - (m:ℚ) ≤ F S

def lowTag : Tags := fun m k => 2*m ≤ 3+k
def highTag : Tags := fun m k => 3+k < 2*m
def negTag : Tags := fun m k => m = 4 ∧ 5 ≤ k ∧ k ≤ 6

lemma budget_six (h : Anchor A g) (hv : Valid A) (six : LowOutputs A g)
    (f : Equiv.Perm (Mask (exterior A g))) : Budget A g f lowTag (5/32) := by
  obtain ⟨K,incl,out,size⟩ := six
  refine ⟨fun S => toll K (exterior A g\S.val) + toll K (f S).val,
    fun _ => add_nonneg (toll_nonneg ..) (toll_nonneg ..),?_,?_⟩
  · rw [endpoints_toll incl size f]
    exact mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
  intro S m k r pos _ _ low
  have b := r.low_six h hv pos low incl out
  have take : K ∩ (exterior A g\S.val) = K\S.val := by
    ext x
    rw [mem_inter,mem_sdiff,mem_sdiff]
    exact ⟨fun a => ⟨a.1,a.2.2⟩,fun a => ⟨a.1,incl a.1,a.2⟩⟩
  have p := toll_lower K (exterior A g\S.val)
  rw [take] at p
  have q := toll_lower K (f S).val
  have b' : ((K\S.val).card : ℚ) + (K∩(f S).val).card + 2 ≤ m := by
    exact_mod_cast (show (K\S.val).card + (K∩(f S).val).card + 2 ≤ m by omega)
  linarith

variable [NeZero M] {z : ZMod M}

lemma Three.bound_two (t : Three A g y z) (h : Anchor A g) (hv : Valid A) :
    measure (family A g negTag) (unitWt M) ≤ 1/8 := by
  have b := family_strip (tags:=negTag) (K:=tips y z) h hv
    (by unfold negTag; intros; omega) (by
      intro i hi
      obtain ⟨_,m,k,⟨rfl,lo,hi⟩,r⟩ := mem_family.mp hi
      exact t.strip_two h hv r lo hi)
  rw [t.branches.tip_card] at b
  norm_num [mass] at b
  exact b

lemma Three.bound_four (t : Three A g y z) (h : Anchor A g) (hv : Valid A) :
    measure (family A g (band 4 7)) (unitWt M) ≤ 1/32 := by
  have b := family_strip (tags:=band 4 7) (K:=otherFour y z) h hv
    (by unfold band; intros; omega) (fun _ hi => t.strip_four h hv (mem_band.mp hi).2)
  rw [t.branches.four] at b
  norm_num [mass] at b
  exact b

lemma budget_three (h : Anchor A g) (hv : Valid A) (t : Three A g y z)
    (f : Equiv.Perm (Mask (exterior A g))) : Budget A g f lowTag (5/32) := by
  refine ⟨fun S => cover (family A g negTag) (unitWt M) S.val +
    cover (family A g (band 4 7)) (unitWt M) S.val,
    fun _ => add_nonneg (cover_nonneg _ _ unitWt_pos) (cover_nonneg _ _ unitWt_pos),?_,?_⟩
  · rw [sum_add_distrib,sum_cover (family_rows ..),sum_cover (family_rows ..),← add_mul]
    exact mul_le_mul_of_nonneg_right
      (by linarith [t.bound_two h hv,t.bound_four h hv]) (by positivity)
  intro S m k r pos big short low
  have dj : Disjoint (S.val\(f S).val) ((f S).val\S.val) :=
    disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1
  obtain ⟨rfl,lo,hi⟩ := t.restrict h hv r.reduce dj pos big short low
  norm_num
  by_cases eq : k = 7
  · exact le_add_of_nonneg_of_le (cover_nonneg _ _ unitWt_pos)
      (cover_rule unitWt_pos (r.member (tags:=band 4 7) ⟨rfl,eq⟩))
  · exact le_add_of_le_of_nonneg
      (cover_rule unitWt_pos (r.member (tags:=negTag) ⟨rfl,lo,by omega⟩))
      (cover_nonneg _ _ unitWt_pos)

lemma budget_low (h : Anchor A g) (hv : Valid A)
    (data : LowOutputs A g ∨ ∃ y z, Three A g y z)
    (f : Equiv.Perm (Mask (exterior A g))) : Budget A g f lowTag (5/32) := by
  rcases data with six | ⟨y,z,t⟩
  · exact budget_six h hv six f
  · exact budget_three h hv t f

end
end FormalCenters
end

section -- FormalCenters.High
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable {i j : Inventory M}

lemma wt_pos (A : Finset (ZMod M)) (g : ZMod M) (i : Inventory M) :
    0 ≤ wt A g i := by unfold wt; split <;> norm_num

lemma flat_fixed (A : Finset (ZMod M)) (g : ZMod M) :
    Fixed A (flat A g) Prod.fst Prod.snd (-(4*g)) where
  toRows := rows_A A g _
  shift i hi := by
    have e := (mem_band.mp hi).2.displacement
    norm_num [zsmul_eq_mul] at e
    exact e

lemma flat_balanced (hi : i ∈ flat A g) : i.1.card = i.2.card :=
  Nat.add_left_cancel (mem_band.mp hi).2.size

lemma flat_pos (h : Anchor A g) (hi : i ∈ flat A g) : 1 ≤ i.1.card := by
  by_contra! p
  have a := flat_balanced hi
  have e := (flat_fixed A g).shift i hi
  rw [card_eq_zero.mp (show i.1.card = 0 by omega),card_eq_zero.mp (show i.2.card = 0 by omega)] at e
  simp [disp,h.nz] at e

lemma cover_high (A : Finset (ZMod M)) (g : ZMod M) {S T : Finset (ZMod M)} {m k : ℕ}
    (r : Rule A g m k S T) (big : 2 ≤ k) (short : m ≤ 4) (high : highTag m k) :
    5 - (m:ℚ) ≤ cover (flat A g) (unitWt M) S + cover (family A g rise) (wt A g) S := by
  unfold highTag at high
  by_cases eq : k = 4
  · have four : m = 4 := by omega
    subst m k
    norm_num
    exact le_add_of_le_of_nonneg
      (cover_rule unitWt_pos (r.member (tags:=band 4 4) ⟨rfl,rfl⟩))
      (cover_nonneg _ _ (wt_pos A g))
  · have hr : rise m k := by unfold rise; omega
    have hit := cover_rule (wt_pos A g) (r.member hr)
    refine le_add_of_nonneg_of_le (cover_nonneg _ _ unitWt_pos) (le_trans ?_ hit)
    by_cases three : m = 3
    · have hC := r.member (tags:=band 3 2) ⟨three,by omega⟩
      rw [wt,if_pos hC,three]
      norm_num
    · have four : m = 4 := by omega
      rw [four,wt]
      split <;> norm_num

end
end FormalCenters
end

section -- FormalCenters.Bound
namespace FormalCenters

open Finset FormalExchange
open FormalCuts hiding step
open Research.Modulus Research.Modulus.SignedRows
noncomputable section
open scoped Classical
variable {M : ℕ} {A S E K P Q : Finset (ZMod M)} {c b a x y g : ZMod M}

variable [NeZero M]

lemma budget_high (h : Anchor A g) (board : Board A) (costs : CenterCosts A)
    (f : Equiv.Perm (Mask (exterior A g))) : Budget A g f highTag (27/32) := by
  refine ⟨fun S => cover (flat A g) (unitWt M) S.val + cover (family A g rise) (wt A g) S.val,
    fun _ => add_nonneg (cover_nonneg _ _ unitWt_pos) (cover_nonneg _ _ (wt_pos A g)),?_,
    fun _ _ _ r _ b t u => cover_high A g r b t u⟩
  rw [sum_add_distrib,sum_cover (family_rows ..),sum_cover (family_rows ..),← add_mul]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [measure_unit]
  have bal (i : Inventory M) (hi : i ∈ flat A g) := flat_balanced hi
  by_cases one : ∃ i ∈ flat A g, i.1.card = 1
  · obtain ⟨i,hi,e⟩ := one
    have first := (flat_fixed A g).balanced_strict board bal (neg_ne_zero.mpr h.nz)
    linarith [costs.pinned g h i hi e]
  · have big (i : Inventory M) (hi : i ∈ flat A g) : 2 ≤ i.1.card := by
      have := flat_pos h hi
      have : i.1.card ≠ 1 := fun e => one ⟨i,hi,e⟩
      omega
    have first := costs.sharp.bound (flat_fixed A g) bal big 0 (.inl rfl)
    linarith [costs.general g h]

lemma budget_exclusion (h : Anchor A g) (board : Board A) (costs : CenterCosts A)
    (data : LowOutputs A g ∨ ∃ y z, Three A g y z) : 2^A.card ≤ M := by
  obtain ⟨f,d,pos,gaps,size,_⟩ :=
    exterior_gaps board.valid h.one (ext_sub A g) (anchor_not_ext A g)
  obtain ⟨L,lp,ls,low⟩ := budget_low h board.valid data f
  obtain ⟨H,hp,hs,high⟩ := budget_high h board costs f
  have point (S : Mask (exterior A g)) (_ : S ∈ univ) :
      5 ≤ (d S : ℚ) + (L S + H S) := by
    have l := lp S
    have u := hp S
    by_cases small : d S ≤ 4
    · obtain ⟨p,k,b,r⟩ := rule_of_gap h board.valid (mem_powerset.mp S.prop)
        (mem_powerset.mp (f S).prop) (pos S) (gaps S)
      rcases le_or_gt (2*d S) (3+k) with le | lt
      · linarith [low S (d S) k r p b small le]
      · linarith [high S (d S) k r p b small lt]
    · have ge : (5:ℚ) ≤ d S := by exact_mod_cast (show 5 ≤ d S by omega)
      linarith
  have full := sum_le_sum point
  rw [sum_const,card_univ,nsmul_eq_mul,cube_size,sum_add_distrib,sum_add_distrib] at full
  have top : (∑ S, (d S : ℚ)) ≤ (M:ℚ) := by exact_mod_cast size
  have lower : (2:ℚ)^A.card ≤ M := by
    rw [← h.ext_size,pow_add]
    linarith
  exact_mod_cast lower

lemma center_exclusion (board : Board A) (short : M < 2^A.card) (noFour : NoFour A)
    (costs : CenterCosts (shift A c)) (size : 6 ≤ (domain A c).card)
    (many : 7 ≤ (domain A c).card ∨ 3 ≤ (starts A c).card) : False := by
  have sub := shift_board board c
  obtain ⟨g,hg,data⟩ := choose_anchor sub (short_at_six board noFour size).translate
    (by rwa [shift_domain_zero,shift_size])
    (by rwa [shift_domain_zero,shift_starts_zero,shift_size,shift_size])
  have := budget_exclusion hg sub costs data
  rw [shift_size] at this
  omega

theorem centers (board : Board A) (short : M < 2^A.card) (noFour : NoFour A)
    (costs : ∀ c, CenterCosts (shift A c)) : SixBound A ∧ FewPaths A := by
  constructor
  · intro c
    by_contra! h
    exact center_exclusion board short noFour (costs c) (by omega) (.inl h)
  · intro c size
    by_contra! h
    exact center_exclusion board short noFour (costs c) size.ge (.inr h)

end
end FormalCenters
end

end Renneson

theorem solution : type_of% @Renneson.FormalCenters.centers := @Renneson.FormalCenters.centers
