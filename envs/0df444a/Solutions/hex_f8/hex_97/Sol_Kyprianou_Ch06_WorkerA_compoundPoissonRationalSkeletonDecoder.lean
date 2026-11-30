-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerA.compoundPoissonRationalSkeletonDecoder
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T08:30:54.279419+00:00
-- url     : https://prove2.me/submissions/295450d6-e4b6-4e6a-9f39-c727249c7342

import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Theorems.hex_64.hex_a7.Thm_levy_foundations_jumpCountLtIff
import Definitions.hex_c3.hex_4d.Def_levy_foundations_piecewisePath
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.Linarith
open MeasureTheory Filter Set
open scoped NNReal
set_option autoImplicit false

/-- The jump count equals the number of arrivals known to precede a given time. -/
theorem cp_count_eq (T : Nat → Real) (hT : StrictMono T)
    (hTop : Tendsto T atTop atTop) (n : Nat) (q : Real)
    (hl : ∀ j < n, T j ≤ q) (hu : q < T n) :
    LevyFoundations.jumpCount T q = n := by
  apply le_antisymm
  · by_contra! h
    exact (not_le_of_gt hu) ((levy_foundations_jumpCountLtIff T hT hTop n q).mp h)
  · by_contra! h
    have hh := hl (LevyFoundations.jumpCount T q) h
    exact (lt_irrefl _) ((levy_foundations_jumpCountLtIff T hT hTop _ q).mpr hh)

/-- A first mismatching arrival would expose a nonzero mark at a rational observation. -/
theorem cp_not_earlier (T U Y Z : Nat → Real)
    (hT : StrictMono T) (hU : StrictMono U)
    (hTop : Tendsto T atTop atTop) (hUtop : Tendsto U atTop atTop)
    (hT0 : 0 < T 0) (hY : ∀ j, Y j ≠ 0)
    (he : ∀ q : ℚ, 0 ≤ (q : Real) →
      LevyFoundations.piecewisePath 0 0 T Y (q : Real) =
        LevyFoundations.piecewisePath 0 0 U Z (q : Real))
    (n : Nat) (hp : ∀ j < n, T j = U j ∧ Y j = Z j) :
    ¬ T n < U n := by
  intro h
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_min h (hT (Nat.lt_succ_self n)))
  have hqU := (lt_min_iff.mp hq').1
  have hqT := (lt_min_iff.mp hq').2
  have hcT := cp_count_eq T hT hTop (n+1) (q : Real)
    (fun j hj => ((hT.monotone (Nat.le_of_lt_succ hj)).trans hq.le)) hqT
  have hcU := cp_count_eq U hU hUtop n (q : Real) (fun j hj => by
    rw [← (hp j hj).1]
    exact (hT hj).le.trans hq.le) hqU
  have hpos : 0 ≤ (q : Real) := ((hT0.trans_le (hT.monotone (Nat.zero_le n))).trans hq).le
  have hh := he q hpos
  simp only [LevyFoundations.piecewisePath,zero_mul,add_zero,zero_add,hcT,hcU,
    Finset.sum_range_succ] at hh
  have hs : ∑ j ∈ Finset.range n, Y j = ∑ j ∈ Finset.range n, Z j :=
    Finset.sum_congr rfl (fun j hj => (hp j (Finset.mem_range.mp hj)).2)
  exact hY n (by linarith)

/-- The countable rational skeleton uniquely identifies every nonzero compound Poisson driver. -/
theorem cp_skeleton_injective (T U Y Z : Nat → Real)
    (hT : StrictMono T) (hU : StrictMono U)
    (hTop : Tendsto T atTop atTop) (hUtop : Tendsto U atTop atTop)
    (hT0 : 0 < T 0) (hU0 : 0 < U 0)
    (hY : ∀ j, Y j ≠ 0) (hZ : ∀ j, Z j ≠ 0)
    (he : ∀ q : ℚ, 0 ≤ (q : Real) →
      LevyFoundations.piecewisePath 0 0 T Y (q : Real) =
        LevyFoundations.piecewisePath 0 0 U Z (q : Real)) :
    T = U ∧ Y = Z := by
  have hall (n : Nat) : T n = U n ∧ Y n = Z n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      have hTU : T n = U n := le_antisymm
        (le_of_not_gt (cp_not_earlier U T Z Y hU hT hUtop hTop hU0 hZ
          (fun q hq => (he q hq).symm) n (fun j hj => ⟨(ih j hj).1.symm,(ih j hj).2.symm⟩)))
        (le_of_not_gt (cp_not_earlier T U Y Z hT hU hTop hUtop hT0 hY he n ih))
      obtain ⟨q,hq,hq'⟩ := exists_rat_btwn
        (lt_min (hT (Nat.lt_succ_self n)) (hTU.symm ▸ hU (Nat.lt_succ_self n)))
      have hcT := cp_count_eq T hT hTop (n+1) (q : Real)
        (fun j hj => (hT.monotone (Nat.le_of_lt_succ hj)).trans hq.le) (lt_min_iff.mp hq').1
      have hcU := cp_count_eq U hU hUtop (n+1) (q : Real) (fun j hj => by
        exact (hU.monotone (Nat.le_of_lt_succ hj)).trans (hTU ▸ hq.le))
        (lt_min_iff.mp hq').2
      have hpos : 0 ≤ (q : Real) := ((hT0.trans_le (hT.monotone (Nat.zero_le n))).trans hq).le
      have hh := he q hpos
      simp only [LevyFoundations.piecewisePath,zero_mul,add_zero,zero_add,hcT,hcU,
        Finset.sum_range_succ] at hh
      have hs : ∑ j ∈ Finset.range n, Y j = ∑ j ∈ Finset.range n, Z j :=
        Finset.sum_congr rfl (fun j hj => (ih j (Finset.mem_range.mp hj)).2)
      exact ⟨hTU,by linarith⟩
  exact ⟨funext (fun n => (hall n).1),funext (fun n => (hall n).2)⟩

/-- Rational observations have a measurable decoder on all admissible driver sequences. -/
theorem solution :
    ∃ R : (ℚ → Real) → ((Nat → Real) × (Nat → Real)),
      Measurable R ∧
      ∀ (T Y : Nat → Real), StrictMono T → Tendsto T atTop atTop →
        0 < T 0 → (∀ j, Y j ≠ 0) →
        R (fun q => LevyFoundations.piecewisePath 0 0 T Y (max 0 (q : Real))) = (T,Y) := by
  classical
  let S := {p : (Nat → Real) × (Nat → Real) |
    0 < p.1 0 ∧ (∀ j, p.1 j < p.1 (j+1)) ∧
      (∀ m : Nat, ∃ j : Nat, (m : Real) ≤ p.1 j) ∧ ∀ j, p.2 j ≠ 0}
  have hT (j : Nat) : Measurable (fun p : (Nat → Real) × (Nat → Real) => p.1 j) :=
    (measurable_pi_apply j).comp measurable_fst
  have hY (j : Nat) : Measurable (fun p : (Nat → Real) × (Nat → Real) => p.2 j) :=
    (measurable_pi_apply j).comp measurable_snd
  have hS : MeasurableSet S := by
    have heq : S = {p | 0 < p.1 0} ∩
        (⋂ j : Nat, {p | p.1 j < p.1 (j+1)}) ∩
        (⋂ m : Nat, ⋃ j : Nat, {p | (m : Real) ≤ p.1 j}) ∩
        (⋂ j : Nat, {p | p.2 j ≠ 0}) := by
      ext p
      simp [S, and_assoc]
    rw [heq]
    exact (((measurableSet_lt measurable_const (hT 0)).inter
      (MeasurableSet.iInter fun j => measurableSet_lt (hT j) (hT (j+1)))).inter
      (MeasurableSet.iInter fun m => MeasurableSet.iUnion fun j =>
        measurableSet_le measurable_const (hT j))).inter
      (MeasurableSet.iInter fun j => (measurableSet_eq_fun (hY j) measurable_const).compl)
  letI : StandardBorelSpace S := hS.standardBorel
  have hmono (p : S) : StrictMono p.val.1 := strictMono_nat_of_lt_succ p.property.2.1
  have htop (p : S) : Tendsto p.val.1 atTop atTop := by
    apply tendsto_atTop.mpr
    intro b
    obtain ⟨m,hm⟩ := exists_nat_ge b
    obtain ⟨j,hj⟩ := p.property.2.2.1 m
    exact eventually_atTop.mpr ⟨j,fun k hk => hm.trans (hj.trans ((hmono p).monotone hk))⟩
  let N (u : Real) (p : S) := LevyFoundations.jumpCount p.val.1 u
  have hN (u : Real) : Measurable (N u) := by
    apply measurable_to_countable'
    intro n
    have he : (N u) ⁻¹' {n} = {p : S | u < p.val.1 n} ∩
        (⋂ j : Fin n, {p : S | p.val.1 j.val ≤ u}) := by
      ext p
      simp only [mem_preimage,mem_singleton_iff,mem_inter_iff,mem_iInter,mem_ofPred_eq]
      constructor
      · intro hn
        refine ⟨?_,?_⟩
        · by_contra! h
          have h' := (levy_foundations_jumpCountLtIff _ (hmono p) (htop p) n u).mpr h
          change n < N u p at h'
          omega
        · intro j
          apply (levy_foundations_jumpCountLtIff _ (hmono p) (htop p) j.val u).mp
          change j.val < N u p
          rw [hn]
          exact j.isLt
      · rintro ⟨hu,hl⟩
        exact cp_count_eq _ (hmono p) (htop p) n u (fun j hj => hl ⟨j,hj⟩) hu
    rw [he]
    exact (measurableSet_lt measurable_const ((hT n).comp measurable_subtype_coe)).inter
      (MeasurableSet.iInter fun j => measurableSet_le
        ((hT j.val).comp measurable_subtype_coe) measurable_const)
  let G (p : S) (q : ℚ) := LevyFoundations.piecewisePath 0 0 p.val.1 p.val.2
    (max 0 (q : Real))
  have hG : Measurable G := by
    apply measurable_pi_iff.mpr
    intro q
    intro A hA
    have he : (fun p : S => G p q) ⁻¹' A =
        ⋃ n : Nat, {p : S | N (max 0 (q : Real)) p = n} ∩
          (fun p : S => ∑ j ∈ Finset.range n, p.val.2 j) ⁻¹' A := by
      ext p
      simp only [mem_preimage,mem_iUnion,mem_inter_iff,mem_ofPred_eq]
      constructor
      · intro h
        refine ⟨N (max 0 (q : Real)) p,rfl,?_⟩
        simpa [G, N, LevyFoundations.piecewisePath] using h
      · rintro ⟨n,hn,h⟩
        simpa [G, LevyFoundations.piecewisePath, ← hn,N] using h
    rw [he]
    exact MeasurableSet.iUnion fun n =>
      (measurableSet_eq_fun (hN _) measurable_const).inter
        ((Finset.measurable_sum _ fun j _ => (hY j).comp measurable_subtype_coe) hA)
  have hinj : Function.Injective G := by
    intro p q he
    apply Subtype.ext
    apply Prod.ext
    · exact (cp_skeleton_injective _ _ _ _ (hmono p) (hmono q) (htop p) (htop q)
        p.property.1 q.property.1 p.property.2.2.2 q.property.2.2.2
        (fun t ht => by simpa [G,max_eq_right ht] using congrFun he t)).1
    · exact (cp_skeleton_injective _ _ _ _ (hmono p) (hmono q) (htop p) (htop q)
        p.property.1 q.property.1 p.property.2.2.2 q.property.2.2.2
        (fun t ht => by simpa [G,max_eq_right ht] using congrFun he t)).2
  have hEmb := hG.measurableEmbedding hinj
  let R := Function.extend G (fun p : S => p.val)
    (fun _ : ℚ → Real => ((fun _ : Nat => (0 : Real)),(fun _ : Nat => (0 : Real))))
  refine ⟨R,hEmb.measurable_extend measurable_subtype_coe measurable_const,?_⟩
  intro T Y hmono htop h0 hY
  have hS' : (T,Y) ∈ S := by
    refine ⟨h0,fun j => hmono (Nat.lt_succ_self j),?_,hY⟩
    intro m
    obtain ⟨j,hj⟩ := eventually_atTop.mp (tendsto_atTop.mp htop (m : Real))
    exact ⟨j,hj j le_rfl⟩
  let p : S := ⟨(T,Y),hS'⟩
  exact congrFun (Function.extend_comp hinj (fun p : S => p.val)
    (fun _ : ℚ → Real => ((fun _ : Nat => (0 : Real)),(fun _ : Nat => (0 : Real))))) p
