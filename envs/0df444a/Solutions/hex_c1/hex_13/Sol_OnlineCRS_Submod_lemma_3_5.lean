-- Prove2me | solution 1 for OnlineCRS.Submod.lemma_3_5
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:23:12.993322+00:00
-- url     : https://prove2.me/submissions/1ddacd02-1f68-48e7-9735-22d632543297

import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Combinatorics.SetFamily.FourFunctions
import Mathlib.Analysis.Convex.Hull
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.SplitIfs
import Mathlib.Tactic.Tauto
import Definitions.hex_cc.hex_e6.Def_NonmonotoneSubmod_Shared_F
import Definitions.hex_4a.hex_2c.Def_NonmonotoneSubmod_Shared_Submodular
import Definitions.hex_ad.hex_f9.Def_OnlineCRS_Submod_CRS
set_option autoImplicit false
set_option maxHeartbeats 4000000
/- Finite-expectation, FKG, and deterministic pruning helpers are adapted with full proofs
from public accepted submission 115ca956-9719-4b3c-aa07-2d811cee2ead by sometik179.
The general monotone-CRS retention argument, including zero coordinates, is developed here.
All native definitions and the target's quantified statement are unchanged. -/


open scoped BigOperators Pointwise
namespace OCRSProof
open Finset
variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable def expect (x : α → ℝ) (g : Finset α → ℝ) : ℝ :=
  ∑ A, OnlineCRS.Matroid.activeProb x A * g A

noncomputable def weightOn (U : Finset α) (x : α → ℝ) (A : Finset α) : ℝ :=
  ∏ e ∈ U, if e ∈ A then x e else 1 - x e

noncomputable def expectOn (U : Finset α) (x : α → ℝ) (g : Finset α → ℝ) : ℝ :=
  ∑ A ∈ U.powerset, weightOn U x A * g A

lemma expect_eq_expectOn (x : α → ℝ) (g : Finset α → ℝ) :
    OCRSProof.expect x g = OCRSProof.expectOn univ x g := by
  simp [OCRSProof.expect, OCRSProof.expectOn, weightOn, OnlineCRS.Matroid.activeProb]

omit [Fintype α] in
lemma weightOn_nonneg (U : Finset α) (x : α → ℝ)
    (hx : ∀ e ∈ U, 0 ≤ x e ∧ x e ≤ 1) (A : Finset α) : 0 ≤ weightOn U x A := by
  apply prod_nonneg
  intro e he
  split_ifs <;> linarith [(hx e he).1, (hx e he).2]

lemma activeProb_nonneg (x : α → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (A : Finset α) : 0 ≤ OnlineCRS.Matroid.activeProb x A := by
  exact weightOn_nonneg univ x (fun e _ => hx e) A

omit [Fintype α] in
lemma weightOn_factor (U : Finset α) (x : α → ℝ) {A : Finset α} (hA : A ⊆ U) :
    weightOn U x A = (∏ e ∈ A, x e) * ∏ e ∈ U \ A, (1 - x e) := by
  rw [weightOn, prod_ite]
  congr 1
  · congr 1
    ext e
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hA h,h⟩⟩
  · congr 1
    ext e
    simp

omit [Fintype α] in
lemma weightOn_sum (U : Finset α) (x : α → ℝ) :
    ∑ A ∈ U.powerset, weightOn U x A = 1 := by
  calc
    _ = ∑ A ∈ U.powerset, (∏ e ∈ A, x e) * ∏ e ∈ U \ A, (1-x e) := by
      apply sum_congr rfl
      intro A hA
      exact weightOn_factor U x (mem_powerset.mp hA)
    _ = ∏ e ∈ U, (x e + (1-x e)) := (Finset.prod_add _ _ _).symm
    _ = 1 := by simp

lemma activeProb_sum (x : α → ℝ) : ∑ A, OnlineCRS.Matroid.activeProb x A = 1 := by
  simpa [weightOn, OnlineCRS.Matroid.activeProb] using weightOn_sum (univ : Finset α) x

lemma expect_const (x : α → ℝ) (a : ℝ) : OCRSProof.expect x (fun _ => a) = a := by
  simp [OCRSProof.expect, ← sum_mul, activeProb_sum]

lemma expect_add (x : α → ℝ) (f g : Finset α → ℝ) :
    OCRSProof.expect x (fun A => f A + g A) = OCRSProof.expect x f + OCRSProof.expect x g := by
  simp [OCRSProof.expect, mul_add, sum_add_distrib]

lemma expect_sub (x : α → ℝ) (f g : Finset α → ℝ) :
    OCRSProof.expect x (fun A => f A - g A) = OCRSProof.expect x f - OCRSProof.expect x g := by
  simp [OCRSProof.expect, mul_sub, sum_sub_distrib]

lemma expect_mul (x : α → ℝ) (a : ℝ) (f : Finset α → ℝ) :
    OCRSProof.expect x (fun A => a * f A) = a * OCRSProof.expect x f := by
  simp [OCRSProof.expect, mul_left_comm, mul_sum]

lemma expect_nonneg (x : α → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (f : Finset α → ℝ) (hf : ∀ A, 0 ≤ f A) : 0 ≤ OCRSProof.expect x f :=
  sum_nonneg fun A _ => mul_nonneg (activeProb_nonneg x hx A) (hf A)

lemma expect_mono (x : α → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    {f g : Finset α → ℝ} (h : ∀ A, f A ≤ g A) : OCRSProof.expect x f ≤ OCRSProof.expect x g :=
  sum_le_sum fun A _ => mul_le_mul_of_nonneg_left (h A) (activeProb_nonneg x hx A)

lemma expect_sum {ι : Type} (s : Finset ι) (x : α → ℝ) (f : ι → Finset α → ℝ) :
    OCRSProof.expect x (fun A => ∑ i ∈ s, f i A) = ∑ i ∈ s, OCRSProof.expect x (f i) := by
  simp only [OCRSProof.expect, mul_sum]
  exact sum_comm

lemma native_F (x : α → ℝ) (f : Finset α → ℝ) :
    NonmonotoneSubmod.Shared.F f x = OCRSProof.expect x f := by
  simp [NonmonotoneSubmod.Shared.F, OCRSProof.expect, OnlineCRS.Matroid.activeProb, mul_comm]

lemma weight_lattice (x : α → ℝ) (A B : Finset α) :
    OnlineCRS.Matroid.activeProb x A * OnlineCRS.Matroid.activeProb x B =
      OnlineCRS.Matroid.activeProb x (A ∩ B) * OnlineCRS.Matroid.activeProb x (A ∪ B) := by
  simp only [OnlineCRS.Matroid.activeProb, ← prod_mul_distrib]
  apply prod_congr rfl
  intro e _
  by_cases ha : e ∈ A <;> by_cases hb : e ∈ B <;> simp [ha,hb, mul_comm]

lemma expect_antitone_mul (x : α → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (f g : Finset α → ℝ) (hf0 : ∀ A, 0 ≤ f A) (hg0 : ∀ A, 0 ≤ g A)
    (hf : Antitone f) (hg : Antitone g) : OCRSProof.expect x f * OCRSProof.expect x g ≤ OCRSProof.expect x (fun A => f A*g A) := by
  have h := fkg (α := OrderDual (Finset α))
    (fun A => f (OrderDual.ofDual A)) (fun A => g (OrderDual.ofDual A))
    (fun A => OnlineCRS.Matroid.activeProb x (OrderDual.ofDual A))
    (fun A => activeProb_nonneg x hx _) hf0 hg0
    (fun _ _ h => hf h) (fun _ _ h => hg h)
    (fun A B => by
      change OnlineCRS.Matroid.activeProb x (OrderDual.ofDual A) *
        OnlineCRS.Matroid.activeProb x (OrderDual.ofDual B) ≤
        OnlineCRS.Matroid.activeProb x (OrderDual.ofDual A ∪ OrderDual.ofDual B) *
        OnlineCRS.Matroid.activeProb x (OrderDual.ofDual A ∩ OrderDual.ofDual B)
      rw [weight_lattice]; exact le_of_eq (mul_comm _ _))
  change OCRSProof.expect x f * OCRSProof.expect x g ≤ (∑ A, OnlineCRS.Matroid.activeProb x A) *
    OCRSProof.expect x (fun A => f A * g A) at h
  simpa [activeProb_sum] using h

omit [Fintype α] in
lemma powerset_sum_insert (U : Finset α) {e : α} (he : e ∉ U) (g : Finset α → ℝ) :
    ∑ A ∈ (insert e U).powerset, g A =
      (∑ A ∈ U.powerset, g A) + ∑ A ∈ U.powerset, g (insert e A) := by
  rw [powerset_insert, sum_union]
  · congr 1
    apply sum_image
    intro A hA B hB h
    have ha : e ∉ A := fun h => he (mem_powerset.mp hA h)
    have hb : e ∉ B := fun h => he (mem_powerset.mp hB h)
    have := congrArg (fun S : Finset α => S.erase e) h
    simpa [ha,hb] using this
  · apply disjoint_left.mpr
    intro A hA hAI
    obtain ⟨B,_,rfl⟩ := mem_image.mp hAI
    exact he (mem_powerset.mp hA (mem_insert_self _ _))

omit [Fintype α] in
lemma weightOn_insert_absent (U : Finset α) (x : α → ℝ) {e : α} (he : e ∉ U)
    {A : Finset α} (hA : A ⊆ U) :
    weightOn (insert e U) x A = (1-x e)*weightOn U x A := by
  have ha : e ∉ A := fun h => he (hA h)
  simp [weightOn, he,ha]

omit [Fintype α] in
lemma weightOn_insert_present (U : Finset α) (x : α → ℝ) {e : α} (he : e ∉ U)
    (A : Finset α) :
    weightOn (insert e U) x (insert e A) = x e*weightOn U x A := by
  simp only [weightOn, prod_insert he, mem_insert_self, if_true]
  congr 1
  apply prod_congr rfl
  intro a ha
  have hne : a ≠ e := fun h => he (h ▸ ha)
  simp [hne]

omit [Fintype α] in
lemma expectOn_insert (U : Finset α) (x : α → ℝ) {e : α} (he : e ∉ U)
    (g : Finset α → ℝ) :
    OCRSProof.expectOn (insert e U) x g = (1-x e)*OCRSProof.expectOn U x g +
      x e*OCRSProof.expectOn U x (fun A => g (insert e A)) := by
  unfold OCRSProof.expectOn
  rw [powerset_sum_insert U he]
  congr 1
  · rw [mul_sum]
    apply sum_congr rfl
    intro A hA
    rw [weightOn_insert_absent U x he (mem_powerset.mp hA)]
    ring
  · rw [mul_sum]
    apply sum_congr rfl
    intro A _
    rw [weightOn_insert_present U x he]
    ring

lemma expect_indicator_extract (x : α → ℝ) (g : Finset α → ℝ) (e : α)
    (hg : ∀ A, g (insert e A) = g A) :
    OCRSProof.expect x (fun A => if e ∈ A then g A else 0) = x e * OCRSProof.expect x g := by
  rw [OCRSProof.expect_eq_expectOn, OCRSProof.expect_eq_expectOn]
  have hu : (univ : Finset α) = insert e (univ.erase e) := (insert_erase (mem_univ e)).symm
  rw [hu, OCRSProof.expectOn_insert _ x (notMem_erase e univ), OCRSProof.expectOn_insert _ x (notMem_erase e univ)]
  have hz : OCRSProof.expectOn (univ.erase e) x (fun A => if e ∈ A then g A else 0) = 0 := by
    apply sum_eq_zero
    intro A hA
    have heA : e ∉ A := fun h => (notMem_erase e univ) (mem_powerset.mp hA h)
    simp [heA]
  simp only [hz, mul_zero, zero_add, mem_insert_self, if_true, hg]
  ring


end OCRSProof
namespace OCRSProof
open Classical Finset
variable {α : Type} [DecidableEq α]
noncomputable def pruneStep (f : Finset α → ℝ) (K S : Finset α) (e : α) : Finset α :=
  if e ∈ K ∧ f S < f (insert e S) then insert e S else S

noncomputable def pruneFrom (f : Finset α → ℝ) (K : Finset α) (L : List α)
    (S : Finset α) : Finset α := L.foldl (pruneStep f K) S

noncomputable def prune (f : Finset α → ℝ) (L : List α) (K : Finset α) : Finset α :=
  pruneFrom f K L ∅

lemma pruneFrom_subset (f : Finset α → ℝ) (K : Finset α) (L : List α)
    (S : Finset α) (hS : S ⊆ K) : pruneFrom f K L S ⊆ K := by
  induction L generalizing S with
  | nil => exact hS
  | cons e L ih =>
    apply ih
    unfold pruneStep
    split_ifs with h
    · exact insert_subset h.1 hS
    · exact hS

lemma prune_subset (f : Finset α → ℝ) (L : List α) (K : Finset α) : prune f L K ⊆ K :=
  pruneFrom_subset f K L ∅ (empty_subset _)

lemma diminishing [Fintype α] (f : Finset α → ℝ) (hf : NonmonotoneSubmod.Shared.Submodular f)
    {A B : Finset α} (hAB : A ⊆ B) {e : α} (he : e ∉ B) :
    f (insert e B) - f B ≤ f (insert e A) - f A := by
  have hi : insert e A ∩ B = A := by
    ext a
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨rfl | ha,hb⟩
      · exact (he hb).elim
      · exact ha
    · intro ha
      exact ⟨Or.inr ha,hAB ha⟩
  have hu : insert e A ∪ B = insert e B := by simp [insert_union, union_eq_right.mpr hAB]
  have h := hf (insert e A) B
  rw [hi,hu] at h
  linarith

noncomputable def gain (f : Finset α → ℝ) (A P : Finset α) (e : α) : ℝ :=
  f (insert e (A ∩ P)) - f (A ∩ P)

noncomputable def reward (f : Finset α → ℝ) (A K P : Finset α) : List α → ℝ
  | [] => 0
  | e::L => (if e ∈ K then max 0 (gain f A P e) else 0) + reward f A K (insert e P) L

noncomputable def activeChain (f : Finset α → ℝ) (A P : Finset α) : List α → ℝ
  | [] => 0
  | e::L => (if e ∈ A then gain f A P e else 0) + activeChain f A (insert e P) L

lemma gain_zero (f : Finset α → ℝ) {A P : Finset α} {e : α} (heA : e ∈ A) (heP : e ∈ P) :
    gain f A P e = 0 := by simp [gain,insert_eq_of_mem (mem_inter.mpr ⟨heA,heP⟩)]

lemma prune_step_lower [Fintype α] (f : Finset α → ℝ)
    (hf : NonmonotoneSubmod.Shared.Submodular f) (A K P S : Finset α)
    (hK : K ⊆ A) (hS : S ⊆ A ∩ P) (e : α) :
    f S + (if e ∈ K then max 0 (gain f A P e) else 0) ≤ f (pruneStep f K S e) := by
  by_cases heK : e ∈ K
  · rw [if_pos heK]
    by_cases heP : e ∈ P
    · rw [gain_zero f (hK heK) heP, max_self]
      simp only [add_zero,pruneStep]
      split_ifs with h
      · exact h.2.le
      · exact le_rfl
    · have hg : gain f A P e ≤ f (insert e S)-f S :=
        diminishing f hf hS (fun h => heP (mem_inter.mp h).2)
      unfold pruneStep
      split_ifs with h
      · have : max 0 (gain f A P e) ≤ f (insert e S)-f S :=
          max_le (by linarith [h.2]) hg
        linarith
      · have hle : f (insert e S) ≤ f S := le_of_not_gt (fun hh => h ⟨heK,hh⟩)
        have : gain f A P e ≤ 0 := by linarith
        simp [max_eq_left this]
  · simp [pruneStep,heK]

lemma prune_step_prefix (f : Finset α → ℝ) (A K P S : Finset α)
    (hK : K ⊆ A) (hS : S ⊆ A ∩ P) (e : α) :
    pruneStep f K S e ⊆ A ∩ insert e P := by
  unfold pruneStep
  split_ifs with h
  · intro a ha
    rcases mem_insert.mp ha with rfl | ha
    · exact mem_inter.mpr ⟨hK h.1,mem_insert_self _ _⟩
    · obtain ⟨haA,haP⟩ := mem_inter.mp (hS ha)
      exact mem_inter.mpr ⟨haA,mem_insert_of_mem haP⟩
  · exact hS.trans (inter_subset_inter (Subset.refl A) (subset_insert e P))

lemma pruneFrom_lower [Fintype α] (f : Finset α → ℝ)
    (hf : NonmonotoneSubmod.Shared.Submodular f) (A K P S : Finset α)
    (hK : K ⊆ A) (hS : S ⊆ A ∩ P) (L : List α) :
    f S + reward f A K P L ≤ f (pruneFrom f K L S) := by
  induction L generalizing P S with
  | nil => simp [reward,pruneFrom]
  | cons e L ih =>
    have h1 := prune_step_lower f hf A K P S hK hS e
    have h2 := ih (insert e P) (pruneStep f K S e) (prune_step_prefix f A K P S hK hS e)
    simp only [reward,pruneFrom,List.foldl_cons] at *
    linarith

lemma activeChain_telescope (f : Finset α → ℝ) (A P : Finset α) (L : List α) :
    activeChain f A P L = f (A ∩ (P ∪ L.toFinset)) - f (A ∩ P) := by
  induction L generalizing P with
  | nil => simp [activeChain]
  | cons e L ih =>
    rw [activeChain,ih]
    have hu : insert e P ∪ L.toFinset = P ∪ (e::L).toFinset := by ext a; simp
    rw [hu]
    by_cases he : e ∈ A
    · have hi : A ∩ insert e P = insert e (A ∩ P) := by ext a; simp [he]
      rw [if_pos he,hi]
      unfold gain
      ring
    · have hi : A ∩ insert e P = A ∩ P := by ext a; by_cases ha : a=e <;> simp_all
      rw [if_neg he,hi]
      ring

lemma gain_antitone [Fintype α] (f : Finset α → ℝ)
    (hf : NonmonotoneSubmod.Shared.Submodular f) (P : Finset α) {e : α} (he : e ∉ P) :
    Antitone (fun A => max 0 (gain f A P e)) := by
  intro A B hAB
  apply max_le_max le_rfl
  exact diminishing f hf (inter_subset_inter hAB (Subset.refl P)) (fun h => he (mem_inter.mp h).2)

lemma gain_insert (f : Finset α → ℝ) (A P : Finset α) {e : α} (he : e ∉ P) :
    gain f (insert e A) P e = gain f A P e := by
  have hi : insert e A ∩ P = A ∩ P := by ext a; by_cases ha : a=e <;> simp_all
  simp [gain,hi]

end OCRSProof
namespace MaxA3bCRS
open Classical Finset OCRSProof OnlineCRS.Matroid
variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable def retention (w : (Finset α → Finset α) → ℝ) (e : α) (A : Finset α) : ℝ :=
  ∑ φ, w φ * if e ∈ φ (insert e A) then 1 else 0

lemma retention_nonneg (w : (Finset α → Finset α) → ℝ) (hw : ∀ φ, 0 ≤ w φ)
    (e : α) (A : Finset α) : 0 ≤ retention w e A := by
  apply sum_nonneg
  intro φ _
  split_ifs <;> simp_all

lemma retention_antitone (w : (Finset α → Finset α) → ℝ)
    (hm : ∀ e (A B : Finset α), e ∈ A → A ⊆ B →
      (∑ φ, w φ * if e ∈ φ B then (1 : ℝ) else 0) ≤
        ∑ φ, w φ * if e ∈ φ A then (1 : ℝ) else 0) (e : α) :
    Antitone (retention w e) := by
  intro A B hAB
  exact hm e (insert e A) (insert e B) (mem_insert_self _ _) (insert_subset_insert e hAB)

lemma retention_insert (w : (Finset α → Finset α) → ℝ) (e : α) (A : Finset α) :
    retention w e (insert e A) = retention w e A := by
  simp only [retention, insert_idem]

lemma balance_term (w : (Finset α → Finset α) → ℝ) (x : α → ℝ) (e : α) :
    (∑ A, activeProb x A * ∑ φ, w φ * (if e ∈ A ∧ e ∈ φ A then (1 : ℝ) else 0)) =
      OCRSProof.expect x (fun A => if e ∈ A then retention w e A else 0) := by
  unfold OCRSProof.expect
  apply sum_congr rfl
  intro A _
  by_cases he : e ∈ A
  · simp only [he, true_and, if_true, retention, insert_eq_of_mem he]
  · simp only [he, false_and, if_false, mul_zero, sum_const_zero]

lemma map_term (w : (Finset α → Finset α) → ℝ)
    (hsub : ∀ φ, w φ ≠ 0 → ∀ A, φ A ⊆ A)
    (x : α → ℝ) (e : α) (m : Finset α → ℝ) :
    (∑ φ, w φ * OCRSProof.expect x (fun A => if e ∈ φ A then m A else 0)) =
      OCRSProof.expect x (fun A => if e ∈ A then retention w e A * m A else 0) := by
  simp only [OCRSProof.expect, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro A _
  by_cases he : e ∈ A
  · simp only [if_pos he, retention, insert_eq_of_mem he, sum_mul, mul_sum]
    apply sum_congr rfl
    intro φ _
    split_ifs <;> ring
  · simp only [if_neg he, mul_zero]
    apply sum_eq_zero
    intro φ _
    by_cases hw : w φ = 0
    · simp [hw]
    · have hn : e ∉ φ A := fun h => he (hsub φ hw A h)
      simp [hn]

lemma one_increment (w : (Finset α → Finset α) → ℝ) (hw : ∀ φ, 0 ≤ w φ)
    (hsub : ∀ φ, w φ ≠ 0 → ∀ A, φ A ⊆ A)
    (hm : ∀ e (A B : Finset α), e ∈ A → A ⊆ B →
      (∑ φ, w φ * if e ∈ φ B then (1 : ℝ) else 0) ≤
        ∑ φ, w φ * if e ∈ φ A then (1 : ℝ) else 0)
    (x : α → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (c : ℝ) (hc : 0 ≤ c)
    (hbal : ∀ e, c * x e ≤ x e * OCRSProof.expect x (retention w e))
    (f : Finset α → ℝ) (hf : NonmonotoneSubmod.Shared.Submodular f)
    (P : Finset α) (e : α) :
    c * OCRSProof.expect x (fun A => if e ∈ A then gain f A P e else 0) ≤
      ∑ φ, w φ * OCRSProof.expect x (fun A => if e ∈ φ A then max 0 (gain f A P e) else 0) := by
  rw [map_term w hsub]
  by_cases he : e ∈ P
  · have hleft : (fun A : Finset α => if e ∈ A then gain f A P e else 0) = fun _ => 0 := by
      funext A
      split_ifs with h
      · exact gain_zero f h he
      · rfl
    have hright : (fun A : Finset α => if e ∈ A then retention w e A * max 0 (gain f A P e) else 0) = fun _ => 0 := by
      funext A
      split_ifs with h
      · simp [gain_zero f h he]
      · rfl
    rw [hleft, hright]
    simp [OCRSProof.expect_const]
  · rw [OCRSProof.expect_indicator_extract x (fun A => gain f A P e) e (fun A => gain_insert f A P he)]
    rw [OCRSProof.expect_indicator_extract x (fun A => retention w e A * max 0 (gain f A P e)) e
      (fun A => by rw [retention_insert, gain_insert f A P he])]
    have hq := hbal e
    have hmn : 0 ≤ OCRSProof.expect x (fun A => max 0 (gain f A P e)) :=
      OCRSProof.expect_nonneg x hx _ (fun _ => le_max_left _ _)
    have hmg : OCRSProof.expect x (fun A => gain f A P e) ≤ OCRSProof.expect x (fun A => max 0 (gain f A P e)) :=
      OCRSProof.expect_mono x hx (fun _ => le_max_right _ _)
    have hfk := OCRSProof.expect_antitone_mul x hx (retention w e) (fun A => max 0 (gain f A P e))
      (retention_nonneg w hw e) (fun _ => le_max_left _ _) (retention_antitone w hm e)
      (gain_antitone f hf P he)
    calc
      c * (x e * OCRSProof.expect x (fun A => gain f A P e)) =
          (c * x e) * OCRSProof.expect x (fun A => gain f A P e) := by ring
      _ ≤ (c * x e) * OCRSProof.expect x (fun A => max 0 (gain f A P e)) :=
        mul_le_mul_of_nonneg_left hmg (mul_nonneg hc (hx e).1)
      _ ≤ (x e * OCRSProof.expect x (retention w e)) * OCRSProof.expect x (fun A => max 0 (gain f A P e)) :=
        mul_le_mul_of_nonneg_right hq hmn
      _ = x e * (OCRSProof.expect x (retention w e) * OCRSProof.expect x (fun A => max 0 (gain f A P e))) := by ring
      _ ≤ x e * OCRSProof.expect x (fun A => retention w e A * max 0 (gain f A P e)) :=
        mul_le_mul_of_nonneg_left hfk (hx e).1

lemma reward_expectation (w : (Finset α → Finset α) → ℝ) (hw : ∀ φ, 0 ≤ w φ)
    (hsub : ∀ φ, w φ ≠ 0 → ∀ A, φ A ⊆ A)
    (hm : ∀ e (A B : Finset α), e ∈ A → A ⊆ B →
      (∑ φ, w φ * if e ∈ φ B then (1 : ℝ) else 0) ≤
        ∑ φ, w φ * if e ∈ φ A then (1 : ℝ) else 0)
    (x : α → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1) (c : ℝ) (hc : 0 ≤ c)
    (hbal : ∀ e, c * x e ≤ x e * OCRSProof.expect x (retention w e))
    (f : Finset α → ℝ) (hf : NonmonotoneSubmod.Shared.Submodular f)
    (P : Finset α) (L : List α) :
    c * OCRSProof.expect x (fun A => activeChain f A P L) ≤
      ∑ φ, w φ * OCRSProof.expect x (fun A => reward f A (φ A) P L) := by
  induction L generalizing P with
  | nil => simp [activeChain, reward, OCRSProof.expect_const]
  | cons e L ih =>
    have h1 := one_increment w hw hsub hm x hx c hc hbal f hf P e
    have h2 := ih (insert e P)
    simp only [activeChain, reward, OCRSProof.expect_add, mul_add, sum_add_distrib]
    exact add_le_add h1 h2

lemma pruning_expectation (w : (Finset α → Finset α) → ℝ)
    (hw : ∀ φ, 0 ≤ w φ) (hsum : ∑ φ, w φ = 1)
    (hsub : ∀ φ, w φ ≠ 0 → ∀ A, φ A ⊆ A)
    (hm : ∀ e (A B : Finset α), e ∈ A → A ⊆ B →
      (∑ φ, w φ * if e ∈ φ B then (1 : ℝ) else 0) ≤
        ∑ φ, w φ * if e ∈ φ A then (1 : ℝ) else 0)
    (x : α → ℝ) (hx : ∀ e, 0 ≤ x e ∧ x e ≤ 1)
    (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hbal : ∀ e, c * x e ≤ x e * OCRSProof.expect x (retention w e))
    (f : Finset α → ℝ) (hf0 : ∀ A, 0 ≤ f A)
    (hf : NonmonotoneSubmod.Shared.Submodular f)
    (L : List α) (hL : ∀ e, e ∈ L) :
    c * NonmonotoneSubmod.Shared.F f x ≤
      ∑ φ, w φ * OCRSProof.expect x (fun A => f (prune f L (φ A))) := by
  have hre := reward_expectation w hw hsub hm x hx c hc0 hbal f hf ∅ L
  have hfull : L.toFinset = univ := by ext e; simp [hL e]
  have hchain : (fun A : Finset α => activeChain f A ∅ L) = fun A => f A - f ∅ := by
    funext A
    simp [activeChain_telescope, hfull]
  rw [hchain, OCRSProof.expect_sub, OCRSProof.expect_const] at hre
  have hsumle : (∑ φ, w φ * (f ∅ + OCRSProof.expect x (fun A => reward f A (φ A) ∅ L))) ≤
      ∑ φ, w φ * OCRSProof.expect x (fun A => f (prune f L (φ A))) := by
    apply sum_le_sum
    intro φ _
    by_cases hw0 : w φ = 0
    · simp [hw0]
    · apply mul_le_mul_of_nonneg_left _ (hw φ)
      rw [← OCRSProof.expect_const x (f ∅), ← OCRSProof.expect_add]
      apply OCRSProof.expect_mono x hx
      intro A
      exact pruneFrom_lower f hf A (φ A) ∅ ∅ (hsub φ hw0 A) (empty_subset _) L
  simp only [mul_add, sum_add_distrib, ← sum_mul, hsum, one_mul] at hsumle
  have hbase : c * f ∅ ≤ f ∅ := by nlinarith [hf0 ∅]
  rw [native_F]
  linarith

end MaxA3bCRS

open OnlineCRS.Submod

/-- Lemma 3.5 (arXiv:1508.00142v2, p. 17; from Chekuri–Vondrák–Zenklusen, Theorem 1.3): for every
non-negative submodular `f` there is a map `η_f` with `η_f(S) ⊆ S`, depending on `f` only, such that for
every monotone `(b, c)`-balanced CRS `π` for a polytope `P ⊆ [0,1]^N` and every `x ∈ bP`,
`E[f(η_f(π(R(x))))] ≥ c · F(x)`. -/
theorem solution {α : Type} [Fintype α] [DecidableEq α] (f : Finset α → ℝ)
    (hf0 : ∀ S, 0 ≤ f S) (hf : NonmonotoneSubmod.Shared.Submodular f) :
    ∃ η : Finset α → Finset α, (∀ S, η S ⊆ S) ∧
      ∀ (P : Set (α → ℝ)), IsPolytope P → ∀ (b c : ℝ),
        0 ≤ b → b ≤ 1 → 0 ≤ c → c ≤ 1 →
        (∀ y ∈ P, ∀ e : α, 0 ≤ y e ∧ y e ≤ 1) →
        ∀ ρ : (α → ℝ) → (Finset α → Finset α) → ℝ,
          IsCRS P ρ → IsBalanced P b c ρ → IsMonotoneCRS ρ →
          ∀ x ∈ b • P,
            c * NonmonotoneSubmod.Shared.F f x ≤
              ∑ A : Finset α, OnlineCRS.Matroid.activeProb x A *
                ∑ φ : Finset α → Finset α, ρ x φ * f (η (φ A)) := by
  classical
  let L : List α := Finset.univ.toList
  have hL : ∀ e : α, e ∈ L := by intro e; simp [L]
  refine ⟨OCRSProof.prune f L, OCRSProof.prune_subset f L, ?_⟩
  intro P hPoly b c hb0 hb1 hc0 hc1 hcube ρ hρ hbal hmono x hx
  have hx01 : ∀ e, 0 ≤ x e ∧ x e ≤ 1 := by
    obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hx
    intro e
    change 0 ≤ b * y e ∧ b * y e ≤ 1
    have hy01 := hcube y hy e
    constructor
    · exact mul_nonneg hb0 hy01.1
    · nlinarith [hy01.1, hy01.2]
  obtain ⟨hw, hsum, hsupport⟩ := hρ x
  have hsub : ∀ φ, ρ x φ ≠ 0 → ∀ A, φ A ⊆ A :=
    fun φ hφ A => (hsupport φ hφ A).1
  have hm : ∀ e (A B : Finset α), e ∈ A → A ⊆ B →
      (∑ φ, ρ x φ * if e ∈ φ B then (1 : ℝ) else 0) ≤
        ∑ φ, ρ x φ * if e ∈ φ A then (1 : ℝ) else 0 :=
    fun e A B he hAB => hmono x e A B he hAB
  have hb : ∀ e, c * x e ≤ x e * OCRSProof.expect x (MaxA3bCRS.retention (ρ x) e) := by
    intro e
    by_cases he : 0 < x e
    · have h := hbal x hx e he
      rw [MaxA3bCRS.balance_term] at h
      rw [OCRSProof.expect_indicator_extract x (MaxA3bCRS.retention (ρ x) e) e
        (MaxA3bCRS.retention_insert (ρ x) e)] at h
      exact h
    · have hz : x e = 0 := le_antisymm (le_of_not_gt he) (hx01 e).1
      simp [hz]
  have h := MaxA3bCRS.pruning_expectation (ρ x) hw hsum hsub hm x hx01 c hc0 hc1
    hb f hf0 hf L hL
  convert h using 1
  unfold OCRSProof.expect
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro φ _
  ring



