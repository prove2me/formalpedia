-- Prove2me | solution 1 for AutobidInapprox.seq_optima_attained
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:54:51.52427+00:00
-- url     : https://prove2.me/submissions/b756f2da-29ea-4d4c-b6b0-9a46a0a3bc82

import Mathlib
import Definitions.hex_be.hex_2d.Def_AutobidInapprox_Sequence
import Theorems.hex_20.hex_9e.Thm_AutobidInapprox_proposition_2_4_existence
import Theorems.hex_05.hex_10.Thm_AutobidInapprox_equilibrium_constant_seq

noncomputable section
open Classical
open AutobidInapprox

namespace SOA

variable {N S : Type} [Fintype N] [Fintype S] (I : Instance N S) (T : ℕ)

abbrev J (T : ℕ) := ↥(Finset.Icc 1 T)

abbrev Z (N S : Type) (T : ℕ) := (J T → N → ℝ) × (J T → N → S → ℝ)

theorem continuous_fold_max (j : S) (s : Finset N) :
    Continuous (fun m : N → ℝ => s.fold max 0 (fun i' => m i' * I.val i' j)) := by
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
    simp only [Finset.fold_insert ha]
    exact ((continuous_apply a).mul continuous_const).max ih

theorem continuous_ho (i : N) (j : S) : Continuous (fun m : N → ℝ => I.highestOther m i j) := by
  unfold Instance.highestOther Instance.bid
  exact continuous_fold_max I j _

/-- Extend a finite sequence to all rounds. -/
def Lm (z : Z N S T) : ℕ → N → ℝ := fun t i => if h : t ∈ Finset.Icc 1 T then z.1 ⟨t, h⟩ i else 1
def Lx (z : Z N S T) : ℕ → N → S → ℝ :=
  fun t i j => if h : t ∈ Finset.Icc 1 T then z.2 ⟨t, h⟩ i j else 0

/-- Restrict a sequence to the rounds `1, …, T`. -/
def res (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) : Z N S T :=
  (fun t i => m t.1 i, fun t i j => x t.1 i j)

theorem sum_lift (z : Z N S T) (F : (N → ℝ) → (N → S → ℝ) → ℝ) :
    ∑ t ∈ Finset.Icc 1 T, F (Lm T z t) (Lx T z t) = ∑ t : J T, F (z.1 t) (z.2 t) := by
  rw [← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun t _ => ?_
  have h1 : Lm T z t = z.1 t := by funext i; simp [Lm, t.2]
  have h2 : Lx T z t = z.2 t := by funext i j; simp [Lx, t.2]
  rw [h1, h2]

theorem sum_res (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) (F : (N → ℝ) → (N → S → ℝ) → ℝ) :
    ∑ t ∈ Finset.Icc 1 T, F (m t) (x t) = ∑ t : J T, F ((res T m x).1 t) ((res T m x).2 t) :=
  (Finset.sum_coe_sort (Finset.Icc 1 T) (fun t => F (m t) (x t))).symm

def revZ (z : Z N S T) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : J T, ∑ i, ∑ j, z.2 t i j * I.highestOther (z.1 t) i j

def welZ (z : Z N S T) : ℝ :=
  (1 / (T : ℝ)) * ∑ t : J T, ∑ i, ∑ j, z.2 t i j * I.val i j

theorem rev_res (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) :
    I.seqRevenue T m x = revZ I T (res T m x) := by
  unfold Instance.seqRevenue revZ
  congr 1
  exact sum_res T m x (fun mm xx => ∑ i, ∑ j, xx i j * I.highestOther mm i j)

theorem wel_res (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ) :
    I.seqWelfare T x = welZ I T (res T m x) := by
  unfold Instance.seqWelfare welZ
  congr 1
  exact sum_res T m x (fun _ xx => ∑ i, ∑ j, xx i j * I.val i j)

theorem rev_lift (z : Z N S T) : I.seqRevenue T (Lm T z) (Lx T z) = revZ I T z := by
  unfold Instance.seqRevenue revZ
  congr 1
  exact sum_lift T z (fun mm xx => ∑ i, ∑ j, xx i j * I.highestOther mm i j)

theorem wel_lift (z : Z N S T) : I.seqWelfare T (Lx T z) = welZ I T z := by
  unfold Instance.seqWelfare welZ
  congr 1
  exact sum_lift T z (fun _ xx => ∑ i, ∑ j, xx i j * I.val i j)

def Q (β : ℝ) : Set (Z N S T) :=
  {z | (∀ t i, 1 ≤ z.1 t i ∧ z.1 t i ≤ I.M) ∧ (∀ t i j, 0 ≤ z.2 t i j ∧ z.2 t i j ≤ 1) ∧
    (∀ t i j, 0 < z.2 t i j → ∀ i', z.1 t i' * I.val i' j ≤ z.1 t i * I.val i j) ∧
    (∀ t j, ∑ i, z.2 t i j = 1) ∧
    ∀ i, (1 / (T : ℝ)) * ∑ t : J T, ∑ j, z.2 t i j * I.val i j ≥
      (1 / (T : ℝ)) * ∑ t : J T, ∑ j, z.2 t i j * I.highestOther (z.1 t) i j - β}

theorem res_mem (β : ℝ) (m : ℕ → N → ℝ) (x : ℕ → N → S → ℝ)
    (h : I.IsSecondPriceSeq T β m x) : res T m x ∈ Q I T β := by
  obtain ⟨_, hA, hR⟩ := h
  refine ⟨fun t i => (hA t.1 t.2).1 i, fun t i j => (hA t.1 t.2).2.1 i j,
    fun t i j hp => (hA t.1 t.2).2.2.1 i j hp, fun t j => (hA t.1 t.2).2.2.2 j, fun i => ?_⟩
  have h1 := sum_res T m x (fun _ xx => ∑ j, xx i j * I.val i j)
  have h2 := sum_res T m x (fun mm xx => ∑ j, xx i j * I.highestOther mm i j)
  have := hR i
  rw [h1, h2] at this
  exact this

theorem lift_mem (hT : 1 ≤ T) (β : ℝ) (z : Z N S T) (hz : z ∈ Q I T β) :
    I.IsSecondPriceSeq T β (Lm T z) (Lx T z) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hz
  refine ⟨hT, fun t ht => ?_, fun i => ?_⟩
  · have em : Lm T z t = z.1 ⟨t, ht⟩ := by funext i; simp [Lm, ht]
    have ex : Lx T z t = z.2 ⟨t, ht⟩ := by funext i j; simp [Lx, ht]
    rw [em, ex]
    exact ⟨h1 _, h2 _, fun i j hp => h3 _ i j hp, h4 _⟩
  · have e1 := sum_lift T z (fun _ xx => ∑ j, xx i j * I.val i j)
    have e2 := sum_lift T z (fun mm xx => ∑ j, xx i j * I.highestOther mm i j)
    rw [e1, e2]
    exact h5 i

theorem isClosed_imp_pos {X : Type} [TopologicalSpace X] {f : X → ℝ} (hf : Continuous f)
    {P : X → Prop} (hP : IsClosed {z | P z}) : IsClosed {z | 0 < f z → P z} := by
  have : {z | 0 < f z → P z} = {z | f z ≤ 0} ∪ {z | P z} := by
    ext z; simp only [Set.mem_setOf_eq, Set.mem_union]
    constructor
    · intro h; by_cases h0 : 0 < f z
      · exact Or.inr (h h0)
      · exact Or.inl (not_lt.1 h0)
    · rintro (h | h) h0
      · linarith
      · exact h
  rw [this]; exact (isClosed_le hf continuous_const).union hP

theorem cont_ho_Z (t : J T) (i : N) (j : S) :
    Continuous fun z : Z N S T => I.highestOther (z.1 t) i j :=
  (continuous_ho I i j).comp (by fun_prop)

theorem continuous_revZ : Continuous (revZ I T : Z N S T → ℝ) := by
  unfold revZ
  have := cont_ho_Z I T
  fun_prop

theorem continuous_welZ : Continuous (welZ I T : Z N S T → ℝ) := by
  unfold welZ
  fun_prop

theorem isClosed_Q (β : ℝ) : IsClosed (Q I T β) := by
  have cm : ∀ t i, Continuous fun z : Z N S T => z.1 t i := fun t i => by fun_prop
  have cx : ∀ t i j, Continuous fun z : Z N S T => z.2 t i j := fun t i j => by fun_prop
  have ch := cont_ho_Z I T
  unfold Q
  simp only [Set.setOf_and, Set.setOf_forall]
  refine IsClosed.inter (isClosed_iInter fun t => isClosed_iInter fun i => ?_) (IsClosed.inter
    (isClosed_iInter fun t => isClosed_iInter fun i => isClosed_iInter fun j => ?_) (IsClosed.inter
    (isClosed_iInter fun t => isClosed_iInter fun i => isClosed_iInter fun j => ?_) (IsClosed.inter
    (isClosed_iInter fun t => isClosed_iInter fun j => ?_) (isClosed_iInter fun i => ?_))))
  · exact (isClosed_le continuous_const (cm t i)).inter (isClosed_le (cm t i) continuous_const)
  · exact (isClosed_le continuous_const (cx t i j)).inter (isClosed_le (cx t i j) continuous_const)
  · apply isClosed_imp_pos (cx t i j)
    simp only [Set.setOf_forall]
    exact isClosed_iInter fun i' => isClosed_le (by fun_prop) (by fun_prop)
  · exact isClosed_eq (by fun_prop) continuous_const
  · exact isClosed_le (by fun_prop) (by fun_prop)

theorem isCompact_Q (β : ℝ) : IsCompact (Q I T β) := by
  have hc : IsCompact ((Set.univ.pi fun _ : J T => Set.univ.pi fun _ : N => Set.Icc (1 : ℝ) I.M) ×ˢ
      (Set.univ.pi fun _ : J T => Set.univ.pi fun _ : N =>
        Set.univ.pi fun _ : S => Set.Icc (0 : ℝ) 1)) :=
    (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc).prod
      (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
        isCompact_Icc)
  refine hc.of_isClosed_subset (isClosed_Q I T β) ?_
  rintro ⟨m, x⟩ ⟨hm, hx, _⟩
  exact ⟨fun t _ i _ => hm t i, fun t _ i _ j _ => hx t i j⟩

end SOA

theorem solution {N S : Type} [Fintype N] [Fintype S] [Nonempty N] (I : Instance N S)
    (hV : I.Valid) (hNR : I.NoReserve) (T : ℕ) (hT : 1 ≤ T) (β : ℝ) (hβ : 0 ≤ β) :
    (∃ m x, I.IsSecondPriceSeq T β m x ∧ ∀ m' x', I.IsSecondPriceSeq T β m' x' →
      I.seqRevenue T m' x' ≤ I.seqRevenue T m x) ∧
    (∃ m x, I.IsSecondPriceSeq T β m x ∧ ∀ m' x', I.IsSecondPriceSeq T β m' x' →
      I.seqRevenue T m x ≤ I.seqRevenue T m' x') ∧
    (∃ m x, I.IsSecondPriceSeq T β m x ∧ ∀ m' x', I.IsSecondPriceSeq T β m' x' →
      I.seqWelfare T x' ≤ I.seqWelfare T x) ∧
    (∃ m x, I.IsSecondPriceSeq T β m x ∧ ∀ m' x', I.IsSecondPriceSeq T β m' x' →
      I.seqWelfare T x ≤ I.seqWelfare T x') := by
  obtain ⟨m0, x0, h0⟩ := proposition_2_4_existence I hV hNR
  have hs0 := (equilibrium_constant_seq I hNR m0 x0 h0 T hT β hβ).1
  have hQne : (SOA.Q I T β).Nonempty := ⟨_, SOA.res_mem I T β _ _ hs0⟩
  have hK := SOA.isCompact_Q I T β
  obtain ⟨z1, hz1, hmax1⟩ := hK.exists_isMaxOn hQne (SOA.continuous_revZ I T).continuousOn
  obtain ⟨z2, hz2, hmin2⟩ := hK.exists_isMinOn hQne (SOA.continuous_revZ I T).continuousOn
  obtain ⟨z3, hz3, hmax3⟩ := hK.exists_isMaxOn hQne (SOA.continuous_welZ I T).continuousOn
  obtain ⟨z4, hz4, hmin4⟩ := hK.exists_isMinOn hQne (SOA.continuous_welZ I T).continuousOn
  refine ⟨⟨_, _, SOA.lift_mem I T hT β z1 hz1, fun m' x' h' => ?_⟩,
    ⟨_, _, SOA.lift_mem I T hT β z2 hz2, fun m' x' h' => ?_⟩,
    ⟨_, _, SOA.lift_mem I T hT β z3 hz3, fun m' x' h' => ?_⟩,
    ⟨_, _, SOA.lift_mem I T hT β z4 hz4, fun m' x' h' => ?_⟩⟩
  · rw [SOA.rev_lift, SOA.rev_res I T m' x']
    exact isMaxOn_iff.1 hmax1 _ (SOA.res_mem I T β m' x' h')
  · rw [SOA.rev_lift, SOA.rev_res I T m' x']
    exact isMinOn_iff.1 hmin2 _ (SOA.res_mem I T β m' x' h')
  · rw [SOA.wel_lift, SOA.wel_res I T m' x']
    exact isMaxOn_iff.1 hmax3 _ (SOA.res_mem I T β m' x' h')
  · rw [SOA.wel_lift, SOA.wel_res I T m' x']
    exact isMinOn_iff.1 hmin4 _ (SOA.res_mem I T β m' x' h')
