-- Prove2me | solution 1 for FourBlockIP.Thm2.framework_instance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T16:21:18.263995+00:00
-- url     : https://prove2.me/submissions/78a41e7d-4273-4667-95a1-64b6bc6e1d0f

import Mathlib
import Definitions.hex_a7.hex_67.Def_FourBlockIP_FPT_Framework
import Definitions.hex_53.hex_94.Def_FourBlockIP_FPT_Convexity
import Definitions.hex_b1.hex_98.Def_FourBlockIP_Thm2_FrameworkInstance
namespace FourBlockIP.Thm2Aux.G
open FourBlockIP.FPT FourBlockIP.Thm2
theorem obj_split (I : Instance) (f : (Var I → ℝ) → ℝ) (g : Var I → ℝ → ℝ)
    (hf : ∀ x, f x = ∑ j, g j (x j)) (y : Fin I.p → ℝ) (x : Fin (I.n * I.t) → ℝ) :
    f (Sum.elim y (fun ij => x (finProdFinEquiv ij))) = fwG I f y + fwF I f x := by
  simp only [fwG, fwF, hf, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  ring
theorem convex_sum_coord {ι : Type*} [Fintype ι] (g : ι → ℝ → ℝ)
    (hg : ∀ j, ConvexOn ℝ Set.univ (g j)) :
    ConvexOn ℝ Set.univ (fun y : ι → ℝ => ∑ j, g j (y j)) := by
  refine ⟨convex_univ, fun u _ v _ a b ha hb hab => ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun j _ =>
    (hg j).2 (Set.mem_univ (u j)) (Set.mem_univ (v j)) ha hb hab
theorem part1 (I : Instance) (f : (Var I → ℝ) → ℝ) (hf : SepConvex f) :
    ConvexOn ℝ Set.univ (fwG I f) ∧ (0 < I.n * I.t → SepConvex (fwF I f)) ∧
      ∀ (y : Fin I.p → ℝ) (x : Fin (I.n * I.t) → ℝ),
        f (Sum.elim y (fun ij => x (finProdFinEquiv ij))) = fwG I f y + fwF I f x := by
  obtain ⟨g, hg, hfg⟩ := hf
  refine ⟨?_, ?_, obj_split I f g hfg⟩
  · have hG : fwG I f = fun y => (∑ j, g (.inl j) (y j)) +
        ((∑ ij, g (.inr ij) 0) - f (fun _ => 0)) := by
      funext y; simp only [fwG, hfg, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]; ring
    rw [hG]
    exact (convex_sum_coord _ fun j => hg _).add_const _
  · intro hnt
    let c0 : Fin (I.n * I.t) := ⟨0, hnt⟩
    let K : ℝ := ∑ j, g (.inl j) 0
    refine ⟨fun c z => g (.inr (finProdFinEquiv.symm c)) z + (if c = c0 then K else 0),
      fun c => (hg _).add_const _, fun x => ?_⟩
    have e1 : fwF I f x = K + ∑ ij, g (.inr ij) (x (finProdFinEquiv ij)) := by
      simp only [fwF, hfg, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, K]
    have e2 : (∑ c, g (.inr (finProdFinEquiv.symm c)) (x c)) =
        ∑ ij, g (.inr ij) (x (finProdFinEquiv ij)) := by
      rw [← Equiv.sum_comp finProdFinEquiv]
      simp only [Equiv.symm_apply_apply]
    rw [e1, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ c0, if_pos (Finset.mem_univ _),
      e2, add_comm]
theorem V_iff (I : Instance) (y : Fin I.p → ℝ) :
    (∀ i, (∑ j, fwV I i j * y j) ≤ fww I i) ↔
      ∀ k, (I.l (.inl k) : ℝ) ≤ y k ∧ y k ≤ I.u (.inl k) := by
  constructor
  · intro h k
    have h1 := h (finSumFinEquiv (.inl k))
    have h2 := h (finSumFinEquiv (.inr k))
    simp only [fwV, fww, Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul, neg_mul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at h1 h2
    exact ⟨by linarith, h1⟩
  · intro h i
    rw [← Equiv.apply_symm_apply finSumFinEquiv i]
    rcases finSumFinEquiv.symm i with k | k
    · simp only [fwV, fww, Equiv.symm_apply_apply, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      exact (h k).2
    · simp only [fwV, fww, Equiv.symm_apply_apply, ite_mul, neg_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.mem_univ, if_true]
      linarith [(h k).1]
theorem part2 (I : Instance) :
    0 < fwRho I ∧ ∀ y : Fin I.p → ℝ, (∀ i, (∑ j, fwV I i j * y j) ≤ fww I i) →
      ∀ j, |y j - fwCenter I j| ≤ fwRho I := by
  refine ⟨by unfold fwRho; positivity, fun y hy j => ?_⟩
  obtain ⟨hl, hu⟩ := (V_iff I y).1 hy j
  have hD : ((I.u (.inl j) - I.l (.inl j)).natAbs : ℝ) ≤
      (domainLength (fun j : Fin I.p => I.l (.inl j)) (fun j => I.u (.inl j)) : ℝ) := by
    exact_mod_cast Finset.le_sup (f := fun j : Fin I.p => (I.u (.inl j) - I.l (.inl j)).natAbs)
      (Finset.mem_univ j)
  have hab : ((I.u (.inl j) : ℝ) - I.l (.inl j)) ≤ ((I.u (.inl j) - I.l (.inl j)).natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs, Int.cast_sub]; exact le_abs_self _
  unfold fwCenter fwRho
  rw [abs_le]
  constructor <;> linarith
theorem fwA_bound (I : Instance) (a c) : |fwA I a c| ≤ (I.delta : ℤ) := by
  unfold fwA
  rcases rowIdx I a with q | ⟨i, q⟩
  · exact I.B_bound _ _ _
  · simp only
    split_ifs
    · exact I.D_bound _ _ _
    · simp
theorem part3 (I : Instance) : ∀ a, (∑ c, (fwA I a c).natAbs) ≤ I.delta * I.t * I.n := by
  intro a
  calc (∑ c, (fwA I a c).natAbs) ≤ ∑ _c : Fin (I.n * I.t), I.delta :=
        Finset.sum_le_sum fun c _ => by
          have := fwA_bound I a c
          have h2 : ((fwA I a c).natAbs : ℤ) ≤ I.delta := by rwa [Int.natCast_natAbs]
          exact_mod_cast h2
    _ = I.delta * I.t * I.n := by simp; ring
theorem rowIdx_inl (I : Instance) (q : Fin I.r) :
    rowIdx I (finSumFinEquiv (.inl q)) = .inl q := by simp [rowIdx]
theorem rowIdx_inr (I : Instance) (i : Fin I.n) (q : Fin I.s) :
    rowIdx I (finSumFinEquiv (.inr (finProdFinEquiv (i, q)))) = .inr (i, q) := by
  simp [rowIdx]
theorem sum_nfold {M : Type*} [AddCommMonoid M] (I : Instance) (h : Fin (I.n * I.t) → M) :
    ∑ c, h c = ∑ i, ∑ j, h (finProdFinEquiv (i, j)) := by
  rw [← Fintype.sum_prod_type']
  exact (Equiv.sum_comp finProdFinEquiv h).symm
theorem glob_row (I : Instance) (q : Fin I.r) (y : Fin I.p → ℤ) (x : Fin (I.n * I.t) → ℤ) :
    (∑ j, fwC I (finSumFinEquiv (.inl q)) j * y j) +
      (∑ c, fwA I (finSumFinEquiv (.inl q)) c * x c) =
    (∑ j, I.A0 q j * y j) + ∑ i, ∑ j, I.B i q j * x (finProdFinEquiv (i, j)) := by
  simp only [fwC, fwA, rowIdx_inl]
  rw [sum_nfold I]
  simp [colIdx]
theorem loc_row (I : Instance) (i : Fin I.n) (q : Fin I.s) (y : Fin I.p → ℤ)
    (x : Fin (I.n * I.t) → ℤ) :
    (∑ j, fwC I (finSumFinEquiv (.inr (finProdFinEquiv (i, q)))) j * y j) +
      (∑ c, fwA I (finSumFinEquiv (.inr (finProdFinEquiv (i, q)))) c * x c) =
    (∑ j, I.C i q j * y j) + ∑ j, I.D i q j * x (finProdFinEquiv (i, j)) := by
  simp only [fwC, fwA, rowIdx_inr]
  rw [sum_nfold I]
  simp [colIdx, ite_mul]
theorem rows_cover (I : Instance) (P : Fin (I.r + I.n * I.s) → Prop) :
    (∀ a, P a) ↔ (∀ q, P (finSumFinEquiv (.inl q))) ∧
      ∀ i q, P (finSumFinEquiv (.inr (finProdFinEquiv (i, q)))) := by
  constructor
  · intro h; exact ⟨fun q => h _, fun i q => h _⟩
  · rintro ⟨h1, h2⟩ a
    rw [← Equiv.apply_symm_apply finSumFinEquiv a]
    rcases finSumFinEquiv.symm a with q | k
    · exact h1 q
    · rw [← Equiv.apply_symm_apply finProdFinEquiv k]
      exact h2 _ _
theorem feas_iff (I : Instance) (y : Fin I.p → ℤ) (x : Fin (I.n * I.t) → ℤ) :
    mixedFeasible (fwA I) (fwC I) (fwl I) (fwu I) (fwb I) (fwV I) (fww I) y x ↔
      Feasible I (Sum.elim y (fun ij => x (finProdFinEquiv ij))) := by
  unfold mixedFeasible Feasible
  rw [rows_cover I, V_iff]
  simp only [glob_row, loc_row, Sum.elim_inl, Sum.elim_inr, fwb, rowIdx_inl, rowIdx_inr]
  have hbd : (∀ j, fwl I j ≤ x j ∧ x j ≤ fwu I j) ↔
      ∀ ij : Fin I.n × Fin I.t, I.l (.inr ij) ≤ x (finProdFinEquiv ij) ∧
        x (finProdFinEquiv ij) ≤ I.u (.inr ij) := by
    simp only [fwl, fwu, colIdx]
    constructor
    · intro h ij; simpa only [Equiv.symm_apply_apply] using h (finProdFinEquiv ij)
    · intro h c; simpa only [Equiv.apply_symm_apply] using h (finProdFinEquiv.symm c)
  rw [hbd]
  constructor
  · rintro ⟨⟨hg, hl⟩, hV, hb⟩
    refine ⟨hg, fun i q => hl i q, ?_⟩
    rintro (k | ij)
    · simp only [Sum.elim_inl]; exact ⟨by exact_mod_cast (hV k).1, by exact_mod_cast (hV k).2⟩
    · exact hb ij
  · rintro ⟨hg, hl, hb⟩
    refine ⟨⟨hg, hl⟩, fun k => ?_, fun ij => hb (.inr ij)⟩
    have := hb (.inl k)
    simp only [Sum.elim_inl] at this
    exact ⟨by exact_mod_cast this.1, by exact_mod_cast this.2⟩
theorem elim_split (I : Instance) (z : Var I → ℤ) :
    Sum.elim (fun j => z (.inl j)) (fun ij => (fun c => z (.inr (finProdFinEquiv.symm c)))
      (finProdFinEquiv ij)) = z := by
  funext v; rcases v with j | ij <;> simp
theorem encode_eq (I : Instance) (y : Fin I.p → ℤ) (x : Fin (I.n * I.t) → ℤ) :
    encodeVec y ++ encodeVec x = encodeBlockVec I (Sum.elim y (fun ij => x (finProdFinEquiv ij))) := by
  unfold encodeVec encodeBlockVec
  simp only [Sum.elim_inl, Sum.elim_inr]
  congr 1
  rw [List.ofFn_mul]
  refine congrArg List.flatten (congrArg List.ofFn (funext fun i => congrArg List.ofFn (funext fun j => ?_)))
  congr 1; ext; simp [finProdFinEquiv]; ring
theorem castVec_elim (I : Instance) (y : Fin I.p → ℤ) (x : Fin (I.n * I.t) → ℤ) :
    castVec (Sum.elim y (fun ij => x (finProdFinEquiv ij)) : Var I → ℤ) =
      Sum.elim (castVec y) (fun ij => castVec x (finProdFinEquiv ij)) := by
  funext v; rcases v with j | ij <;> rfl
theorem part4 (I : Instance) (f : (Var I → ℝ) → ℝ) (hf : SepConvex f) (out : List ℤ)
    (h : mixedCorrect (fwA I) (fwC I) (fwl I) (fwu I) (fwb I) (fwV I) (fww I)
        (fwG I f) (fwF I f) out) : CorrectOutput I f out := by
  obtain ⟨-, -, hobj⟩ := part1 I f hf
  have hobj' : ∀ y x, fwG I f (castVec y) + fwF I f (castVec x) =
      f (castVec (Sum.elim y (fun ij => x (finProdFinEquiv ij)) : Var I → ℤ)) := by
    intro y x; rw [castVec_elim, hobj]
  have hex : (∃ y x, mixedFeasible (fwA I) (fwC I) (fwl I) (fwu I) (fwb I) (fwV I) (fww I) y x)
      ↔ ∃ z, Feasible I z := by
    constructor
    · rintro ⟨y, x, hyx⟩; exact ⟨_, (feas_iff I y x).1 hyx⟩
    · rintro ⟨z, hz⟩
      refine ⟨fun j => z (.inl j), fun c => z (.inr (finProdFinEquiv.symm c)), ?_⟩
      rw [feas_iff, elim_split]; exact hz
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1.trans (not_congr hex), fun hz => ?_⟩
  obtain ⟨y, x, hyx, hopt, hout⟩ := h2 (hex.2 hz)
  refine ⟨_, ⟨(feas_iff I y x).1 hyx, fun z' hz' => ?_⟩, by rw [hout, encode_eq]⟩
  have := hopt (fun j => z' (.inl j)) (fun c => z' (.inr (finProdFinEquiv.symm c)))
    (by rw [feas_iff, elim_split]; exact hz')
  rw [hobj', hobj', elim_split] at this
  exact this
theorem framework_instance (I : Instance) :
    (∀ f : (Var I → ℝ) → ℝ, SepConvex f →
      ConvexOn ℝ Set.univ (fwG I f) ∧ (0 < I.n * I.t → SepConvex (fwF I f)) ∧
      ∀ (y : Fin I.p → ℝ) (x : Fin (I.n * I.t) → ℝ),
        f (Sum.elim y (fun ij => x (finProdFinEquiv ij))) = fwG I f y + fwF I f x) ∧
    (0 < fwRho I ∧ ∀ y : Fin I.p → ℝ, (∀ i, (∑ j, fwV I i j * y j) ≤ fww I i) →
      ∀ j, |y j - fwCenter I j| ≤ fwRho I) ∧
    (∀ a, (∑ c, (fwA I a c).natAbs) ≤ I.delta * I.t * I.n) ∧
    (∀ f : (Var I → ℝ) → ℝ, SepConvex f → ∀ out : List ℤ,
      mixedCorrect (fwA I) (fwC I) (fwl I) (fwu I) (fwb I) (fwV I) (fww I)
        (fwG I f) (fwF I f) out → CorrectOutput I f out) :=
  ⟨part1 I, part2 I, part3 I, part4 I⟩
end FourBlockIP.Thm2Aux.G
open FourBlockIP.FPT FourBlockIP.Thm2 in
theorem solution (I : Instance) :
    (∀ f : (Var I → ℝ) → ℝ, SepConvex f →
      ConvexOn ℝ Set.univ (fwG I f) ∧ (0 < I.n * I.t → SepConvex (fwF I f)) ∧
      ∀ (y : Fin I.p → ℝ) (x : Fin (I.n * I.t) → ℝ),
        f (Sum.elim y (fun ij => x (finProdFinEquiv ij))) = fwG I f y + fwF I f x) ∧
    (0 < fwRho I ∧ ∀ y : Fin I.p → ℝ, (∀ i, (∑ j, fwV I i j * y j) ≤ fww I i) →
      ∀ j, |y j - fwCenter I j| ≤ fwRho I) ∧
    (∀ a, (∑ c, (fwA I a c).natAbs) ≤ I.delta * I.t * I.n) ∧
    (∀ f : (Var I → ℝ) → ℝ, SepConvex f → ∀ out : List ℤ,
      mixedCorrect (fwA I) (fwC I) (fwl I) (fwu I) (fwb I) (fwV I) (fww I)
        (fwG I f) (fwF I f) out → CorrectOutput I f out) :=
  FourBlockIP.Thm2Aux.G.framework_instance I
