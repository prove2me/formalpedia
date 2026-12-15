-- Prove2me | solution 1 for CommitFrontRun.proposition_2
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:17:55.342032+00:00
-- url     : https://prove2.me/submissions/c16e4168-ab78-4e9a-8953-df5d4981ec4f

import Mathlib
import Theorems.hex_1b.hex_88.Thm_AGT_brouwer_fixed_point
import Definitions.hex_2c.hex_da.Def_CommitFrontRun_Model_IsEquilibrium
import Definitions.hex_75.hex_82.Def_CommitFrontRun_Model_piValue
import Definitions.hex_c1.hex_f1.Def_CommitFrontRun_Model_threatTotal
import Definitions.hex_f8.hex_3b.Def_CommitFrontRun_Model_frontRunOnPath

namespace CommitFrontRun

theorem nashGen {ι : Type} [Fintype ι] (P : ι → Type) [∀ i, Fintype (P i)] [∀ i, Nonempty (P i)]
    (w : (∀ i, P i → ℝ) → ∀ i, P i → ℝ) (hw : ∀ i a, Continuous (fun x => w x i a)) :
    ∃ x : ∀ i, P i → ℝ, (∀ i a, 0 ≤ x i a) ∧ (∀ i, ∑ a, x i a = 1) ∧
      ∀ i a, w x i a ≤ ∑ b, x i b * w x i b := by
  classical
  set K : Set (∀ i, P i → ℝ) := {x | (∀ i a, 0 ≤ x i a) ∧ ∀ i, ∑ a, x i a = 1} with hK
  have hKconv : Convex ℝ K := by
    intro x hx y hy a b ha hb hab
    refine ⟨fun i c => ?_, fun i => ?_⟩
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      have := hx.1 i c; have := hy.1 i c
      positivity
    · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
        hx.2 i, hy.2 i]
      linarith
  have hKcpt : IsCompact K := by
    apply Metric.isCompact_of_isClosed_isBounded
    · have : K = (⋂ i, ⋂ a, {x : ∀ i, P i → ℝ | 0 ≤ x i a}) ∩ (⋂ i, {x | ∑ a, x i a = 1}) := by
        ext x; simp [hK]
      rw [this]
      refine IsClosed.inter (isClosed_iInter fun i => isClosed_iInter fun a => ?_)
        (isClosed_iInter fun i => ?_)
      · exact isClosed_le continuous_const (by fun_prop)
      · exact isClosed_eq (by fun_prop) continuous_const
    · refine (Metric.isBounded_closedBall (x := (0 : ∀ i, P i → ℝ)) (r := 1)).subset ?_
      intro x hx
      rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro a
      rw [Real.norm_of_nonneg (hx.1 i a)]
      calc x i a ≤ ∑ b, x i b :=
            Finset.single_le_sum (f := fun b => x i b) (fun b _ => hx.1 i b) (Finset.mem_univ a)
        _ = 1 := hx.2 i
  have hKne : K.Nonempty := by
    refine ⟨fun i a => 1 / (Fintype.card (P i) : ℝ), fun i a => by positivity, fun i => ?_⟩
    have : (Fintype.card (P i) : ℝ) ≠ 0 := by
      have : 0 < Fintype.card (P i) := Fintype.card_pos
      positivity
    simp [Finset.sum_const, Finset.card_univ]
  let cur : (∀ i, P i → ℝ) → ι → ℝ := fun x i => ∑ b, x i b * w x i b
  let g : (∀ i, P i → ℝ) → ∀ i, P i → ℝ := fun x i a => max 0 (w x i a - cur x i)
  have hcur : ∀ i, Continuous (fun x => cur x i) := fun i =>
    continuous_finsetSum _ fun b _ => (by fun_prop : Continuous fun x : (∀ i, P i → ℝ) => x i b).mul (hw i b)
  have hg : ∀ i a, Continuous (fun x => g x i a) := fun i a =>
    continuous_const.max ((hw i a).sub (hcur i))
  have hg0 : ∀ x i a, 0 ≤ g x i a := fun x i a => le_max_left _ _
  let T : (∀ i, P i → ℝ) → ∀ i, P i → ℝ := fun x i a =>
    (x i a + g x i a) / (1 + ∑ b, g x i b)
  have hT : Continuous T := by
    refine continuous_pi fun i => continuous_pi fun a => ?_
    refine Continuous.div ((by fun_prop : Continuous fun x : (∀ i, P i → ℝ) => x i a).add (hg i a))
      (continuous_const.add (continuous_finsetSum _ fun b _ => hg i b)) fun x => ?_
    have : 0 ≤ ∑ b, g x i b := Finset.sum_nonneg fun b _ => hg0 x i b
    linarith
  have hmaps : Set.MapsTo T K K := by
    intro x hx
    have hpos : ∀ i, 0 < 1 + ∑ b, g x i b := fun i => by
      have : 0 ≤ ∑ b, g x i b := Finset.sum_nonneg fun b _ => hg0 x i b
      linarith
    refine ⟨fun i a => ?_, fun i => ?_⟩
    · exact div_nonneg (add_nonneg (hx.1 i a) (hg0 x i a)) (hpos i).le
    · show ∑ a, (x i a + g x i a) / (1 + ∑ b, g x i b) = 1
      rw [← Finset.sum_div, Finset.sum_add_distrib, hx.2 i]
      exact div_self (hpos i).ne'
  obtain ⟨x, hxK, hfix⟩ := AGT.brouwer_fixed_point hKconv hKcpt hKne T hT.continuousOn hmaps
  refine ⟨x, hxK.1, hxK.2, fun i a => ?_⟩
  have hGnn : 0 ≤ ∑ b, g x i b := Finset.sum_nonneg fun b _ => hg0 x i b
  have hga : ∀ a, g x i a = x i a * ∑ b, g x i b := by
    intro a
    have h1 : T x i a = x i a := by rw [hfix]
    have hp : 0 < 1 + ∑ b, g x i b := by linarith
    simp only [T] at h1
    rw [div_eq_iff hp.ne'] at h1
    linarith
  have hG : ∑ b, g x i b = 0 := by
    by_contra hne
    have hGpos : 0 < ∑ b, g x i b := lt_of_le_of_ne hGnn (Ne.symm hne)
    -- every a with x i a > 0 has g > 0
    have hpos : ∀ b, 0 ≤ x i b * (w x i b - cur x i) := by
      intro b
      rcases (hxK.1 i b).eq_or_lt with h | h
      · rw [← h]; simp
      · have : 0 < g x i b := by rw [hga b]; positivity
        have h2 : 0 < max 0 (w x i b - cur x i) := this
        have : 0 < w x i b - cur x i := by
          rcases lt_max_iff.mp h2 with h3 | h3
          · exact absurd h3 (lt_irrefl _)
          · exact h3
        positivity
    have hsum : ∑ b, x i b * (w x i b - cur x i) = 0 := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hxK.2 i, one_mul]
      simp [cur]
    have hall : ∀ b, x i b * (w x i b - cur x i) = 0 := by
      intro b
      exact ((Finset.sum_eq_zero_iff_of_nonneg (fun b _ => hpos b)).mp hsum) b (Finset.mem_univ b)
    -- pick b with x i b > 0
    obtain ⟨b, hb⟩ : ∃ b, 0 < x i b := by
      by_contra hno
      push Not at hno
      have : ∑ b, x i b ≤ 0 := Finset.sum_nonpos fun b _ => hno b
      have := hxK.2 i
      linarith
    have h1 : w x i b - cur x i = 0 := by
      have := hall b
      rcases mul_eq_zero.mp this with h | h
      · exact absurd h hb.ne'
      · exact h
    have h2 : g x i b = 0 := by simp [g, h1]
    rw [hga b] at h2
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hb.ne'
    · exact hne h
  have : g x i a = 0 := by rw [hga a, hG]; simp
  have h3 : max 0 (w x i a - cur x i) = 0 := this
  have := le_max_right 0 (w x i a - cur x i)
  rw [h3] at this
  show w x i a ≤ cur x i
  linarith


set_option linter.unusedSectionVars false

section Game
variable {S Msg : Type} [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype Msg] [DecidableEq Msg] [Nonempty Msg]

abbrev BP (Msg : Type) := Option (Option (Msg × (Msg → Bool)))

abbrev PT (S Msg : Type) : Option S → Type
  | none => BP Msg
  | some _ => Fin 3

instance instFintypePT : ∀ i, Fintype (PT S Msg i)
  | none => inferInstanceAs (Fintype (BP Msg))
  | some _ => inferInstanceAs (Fintype (Fin 3))

instance instNonemptyPT : ∀ i, Nonempty (PT S Msg i)
  | none => ⟨(none : BP Msg)⟩
  | some _ => ⟨(0 : Fin 3)⟩

def indB (b : BP Msg) (m : Msg) : ℝ :=
  match b with
  | some (some (_, F)) => if F m then 1 else 0
  | _ => 0

def tB (y : BP Msg → ℝ) (m : Msg) : ℝ := ∑ b, y b * indB b m

def wAs (M : Model S Msg) (y : BP Msg → ℝ) (s : S) : Fin 3 → ℝ :=
  ![0, -M.c, -M.c + M.β * (-M.c + (1 - M.q * tB y (M.σA s)) * M.PA s)]

def wBs (M : Model S Msg) (z : S → Fin 3 → ℝ) : BP Msg → ℝ
  | none => 0
  | some none => -M.c * ∑ s, M.p s * (z s 1 + z s 2)
  | some (some (σ, F)) => -M.c * ∑ s, M.p s * (z s 1 + z s 2) +
      M.β * ∑ s, M.p s * z s 2 * (if F (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0)

def wGame (M : Model S Msg) (x : ∀ i, PT S Msg i → ℝ) : ∀ i, PT S Msg i → ℝ
  | none => wBs M (fun s => x (some s))
  | some s => wAs M (x none) s

theorem cx (S Msg : Type) [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype Msg] [DecidableEq Msg] [Nonempty Msg] (i : Option S) (a : PT S Msg i) :
    Continuous (fun x : (∀ i, PT S Msg i → ℝ) => x i a) :=
  (continuous_apply a).comp (continuous_apply i)

theorem wGame_cont (M : Model S Msg) : ∀ i a, Continuous (fun x => wGame M x i a) := by
  intro i a
  cases i with
  | none =>
    rcases a with _ | _ | ⟨σ, F⟩
    · simp [wGame, wBs]; exact continuous_const
    · simp only [wGame, wBs]
      refine continuous_const.mul (continuous_finsetSum _ fun s _ => continuous_const.mul ?_)
      exact (cx S Msg (some s) (1 : Fin 3)).add (cx S Msg (some s) (2 : Fin 3))
    · simp only [wGame, wBs]
      refine Continuous.add (continuous_const.mul (continuous_finsetSum _ fun s _ => continuous_const.mul ?_))
        (continuous_const.mul (continuous_finsetSum _ fun s _ => ?_))
      · exact (cx S Msg (some s) (1 : Fin 3)).add (cx S Msg (some s) (2 : Fin 3))
      · exact (continuous_const.mul (cx S Msg (some s) (2 : Fin 3))).mul continuous_const
  | some s =>
    have hy : Continuous (fun x : (∀ i, PT S Msg i → ℝ) => tB (x none) (M.σA s)) := by
      unfold tB
      exact continuous_finsetSum _ fun b _ => (cx S Msg none b).mul continuous_const
    fin_cases a
    · exact continuous_const
    · exact continuous_const
    · simp only [wGame, wAs]
      show Continuous fun x : (∀ i, PT S Msg i → ℝ) => -M.c + M.β * (-M.c + (1 - M.q * tB (x none) (M.σA s)) * M.PA s)
      exact continuous_const.add (continuous_const.mul (continuous_const.add ((continuous_const.sub (continuous_const.mul hy)).mul continuous_const)))



theorem sum_BCommit (f : BCommit Msg → ℝ) :
    ∑ o, f o = f BCommit.none + f BCommit.clone + ∑ σ, f (BCommit.guess σ) := by
  let e : Option (Option Msg) ≃ BCommit Msg :=
    { toFun := fun o => match o with
        | none => BCommit.none
        | some none => BCommit.clone
        | some (some σ) => BCommit.guess σ
      invFun := fun o => match o with
        | BCommit.none => none
        | BCommit.clone => some none
        | BCommit.guess σ => some (some σ)
      left_inv := by rintro (_|_|_) <;> rfl
      right_inv := by rintro (_|_|_) <;> rfl }
  rw [← Equiv.sum_comp e f, Fintype.sum_option, Fintype.sum_option]
  simp only [e, Equiv.coe_fn_mk]
  ring

theorem sum_BP (g : BP Msg → ℝ) :
    ∑ b, g b = g none + g (some none) + ∑ σ, ∑ F : Msg → Bool, g (some (some (σ, F))) := by
  rw [Fintype.sum_option, Fintype.sum_option, Fintype.sum_prod_type]; ring

noncomputable def mkA (z : S → Fin 3 → ℝ) (hz0 : ∀ s a, 0 ≤ z s a) (hz1 : ∀ s, ∑ a, z s a = 1) : StratA S where
  commit s := z s 1 + z s 2
  reveal s := if z s 1 + z s 2 = 0 then 1 else z s 2 / (z s 1 + z s 2)
  commit_mem s := by
    have := hz1 s; rw [Fin.sum_univ_three] at this
    have := hz0 s 0; have := hz0 s 1; have := hz0 s 2
    constructor <;> linarith
  reveal_mem s := by
    by_cases h : z s 1 + z s 2 = 0
    · simp [h]
    · simp only [h, if_false]
      have h1 := hz0 s 1; have h2 := hz0 s 2
      have hp : 0 < z s 1 + z s 2 := lt_of_le_of_ne (by positivity) (Ne.symm h)
      constructor
      · positivity
      · rw [div_le_one hp]; linarith

theorem mkA_cr (z : S → Fin 3 → ℝ) (hz0 : ∀ s a, 0 ≤ z s a) (hz1 : ∀ s, ∑ a, z s a = 1) (s : S) :
    (mkA z hz0 hz1).commit s * (mkA z hz0 hz1).reveal s = z s 2 := by
  show (z s 1 + z s 2) * (if z s 1 + z s 2 = 0 then 1 else z s 2 / (z s 1 + z s 2)) = z s 2
  by_cases h : z s 1 + z s 2 = 0
  · have h1 := hz0 s 1; have h2 := hz0 s 2
    simp only [h, if_true]
    linarith
  · simp only [h, if_false]
    field_simp

noncomputable def mkB (y : BP Msg → ℝ) (hy0 : ∀ b, 0 ≤ y b) (hy1 : ∑ b, y b = 1) : StratB Msg where
  μ o := match o with
    | BCommit.none => y none
    | BCommit.clone => y (some none)
    | BCommit.guess σ => ∑ F : Msg → Bool, y (some (some (σ, F)))
  μ_nonneg o := by
    cases o with
    | none => exact hy0 _
    | clone => exact hy0 _
    | guess σ => exact Finset.sum_nonneg fun F _ => hy0 _
  μ_sum := by
    rw [sum_BCommit]
    rw [sum_BP] at hy1
    simpa using hy1
  fire σ m :=
    if (∑ F : Msg → Bool, y (some (some (σ, F)))) = 0 then 0
    else (∑ F : Msg → Bool, y (some (some (σ, F))) * (if F m then 1 else 0)) /
      ∑ F : Msg → Bool, y (some (some (σ, F)))
  fire_mem σ m := by
    by_cases h : (∑ F : Msg → Bool, y (some (some (σ, F)))) = 0
    · simp [h]
    · simp only [h, if_false]
      have hp : 0 < ∑ F : Msg → Bool, y (some (some (σ, F))) :=
        lt_of_le_of_ne (Finset.sum_nonneg fun F _ => hy0 _) (Ne.symm h)
      constructor
      · exact div_nonneg (Finset.sum_nonneg fun F _ => mul_nonneg (hy0 _) (by split_ifs <;> norm_num)) hp.le
      · rw [div_le_one hp]
        exact Finset.sum_le_sum fun F _ => mul_le_of_le_one_right (hy0 _) (by split_ifs <;> norm_num)

theorem mkB_mu_fire (y : BP Msg → ℝ) (hy0 : ∀ b, 0 ≤ y b) (hy1 : ∑ b, y b = 1) (σ m : Msg) :
    (mkB y hy0 hy1).μ (BCommit.guess σ) * (mkB y hy0 hy1).fire σ m =
      ∑ F : Msg → Bool, y (some (some (σ, F))) * (if F m then 1 else 0) := by
  show (∑ F : Msg → Bool, y (some (some (σ, F)))) *
    (if (∑ F : Msg → Bool, y (some (some (σ, F)))) = 0 then 0
    else (∑ F : Msg → Bool, y (some (some (σ, F))) * (if F m then 1 else 0)) /
      ∑ F : Msg → Bool, y (some (some (σ, F)))) = _
  by_cases h : (∑ F : Msg → Bool, y (some (some (σ, F)))) = 0
  · have h0 := (Finset.sum_eq_zero_iff_of_nonneg (fun F _ => hy0 (some (some (σ, F))))).mp h
    simp only [h, if_true, mul_zero]
    symm
    exact Finset.sum_eq_zero fun F _ => by simp [h0 F (Finset.mem_univ F)]
  · simp only [h, if_false]
    exact mul_div_cancel₀ _ h

theorem mkB_threat (y : BP Msg → ℝ) (hy0 : ∀ b, 0 ≤ y b) (hy1 : ∑ b, y b = 1) (m : Msg) :
    (mkB y hy0 hy1).threat m = tB y m := by
  unfold StratB.threat tB
  rw [sum_BP]
  simp only [indB, mul_zero, zero_add, add_zero]
  exact Finset.sum_congr rfl fun σ _ => mkB_mu_fire y hy0 hy1 σ m


theorem A_opt (M : Model S Msg) (y : BP Msg → ℝ) (hy0 : ∀ b, 0 ≤ y b) (hy1 : ∑ b, y b = 1)
    (z : S → Fin 3 → ℝ) (hz0 : ∀ s a, 0 ≤ z s a) (hz1 : ∀ s, ∑ a, z s a = 1)
    (hNA : ∀ s a, wAs M y s a ≤ ∑ b, z s b * wAs M y s b) (A' : StratA S) :
    M.payoffA A' (mkB y hy0 hy1) ≤ M.payoffA (mkA z hz0 hz1) (mkB y hy0 hy1) := by
  unfold Model.payoffA
  refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (M.p_nonneg s)
  unfold Model.stateValueA
  rw [mkB_threat]
  have hcr := mkA_cr z hz0 hz1 s
  set R := -M.c + (1 - M.q * tB y (M.σA s)) * M.PA s with hR
  have hcur : (mkA z hz0 hz1).commit s * (-M.c + M.β * ((mkA z hz0 hz1).reveal s * R))
      = ∑ b, z s b * wAs M y s b := by
    have e : (mkA z hz0 hz1).commit s * (-M.c + M.β * ((mkA z hz0 hz1).reveal s * R))
        = (mkA z hz0 hz1).commit s * (-M.c) + M.β * ((mkA z hz0 hz1).commit s * (mkA z hz0 hz1).reveal s) * R := by ring
    rw [e, hcr, Fin.sum_univ_three]
    show (z s 1 + z s 2) * (-M.c) + M.β * z s 2 * R = z s 0 * 0 + z s 1 * (-M.c) + z s 2 * (-M.c + M.β * R)
    ring
  rw [hcur]
  have h0 : 0 ≤ ∑ b, z s b * wAs M y s b := by simpa [wAs] using hNA s 0
  have h1 : -M.c ≤ ∑ b, z s b * wAs M y s b := hNA s 1
  have h2 : -M.c + M.β * R ≤ ∑ b, z s b * wAs M y s b := hNA s 2
  obtain ⟨⟨hx0, hx1⟩, ⟨hy0', hy1'⟩⟩ := And.intro (A'.commit_mem s) (A'.reveal_mem s)
  set x := A'.commit s
  set r := A'.reveal s
  set cur := ∑ b, z s b * wAs M y s b
  have e : x * (-M.c + M.β * (r * R)) = (1 - x) * 0 + (x * (1 - r)) * (-M.c) + (x * r) * (-M.c + M.β * R) := by ring
  rw [e]
  have w0 : 0 ≤ 1 - x := by linarith
  have w1 : 0 ≤ x * (1 - r) := mul_nonneg hx0 (by linarith)
  have w2 : 0 ≤ x * r := mul_nonneg hx0 hy0'
  nlinarith [mul_le_mul_of_nonneg_left h0 w0, mul_le_mul_of_nonneg_left h1 w1,
    mul_le_mul_of_nonneg_left h2 w2]

theorem payB_expand (M : Model S Msg) (z : S → Fin 3 → ℝ) (hz0 : ∀ s a, 0 ≤ z s a)
    (hz1 : ∀ s, ∑ a, z s a = 1) (B' : StratB Msg) :
    M.payoffB (mkA z hz0 hz1) B' =
      -M.c * (∑ s, M.p s * (z s 1 + z s 2)) * (1 - B'.μ BCommit.none) +
      M.β * ∑ σ, ∑ s, M.p s * z s 2 * (B'.μ (BCommit.guess σ) * B'.fire σ (M.σA s)) *
        (M.q * M.PtB σ (M.σA s) s - M.f) := by
  unfold Model.payoffB
  have h : ∀ s, M.p s * (mkA z hz0 hz1).commit s *
      (-M.c * (1 - B'.μ BCommit.none) + M.β * (mkA z hz0 hz1).reveal s *
        ∑ σ, B'.μ (BCommit.guess σ) * B'.fire σ (M.σA s) * (M.q * M.PtB σ (M.σA s) s - M.f))
      = M.p s * (z s 1 + z s 2) * (-M.c * (1 - B'.μ BCommit.none)) +
        M.β * ∑ σ, M.p s * z s 2 * (B'.μ (BCommit.guess σ) * B'.fire σ (M.σA s)) *
          (M.q * M.PtB σ (M.σA s) s - M.f) := by
    intro s
    have hcr := mkA_cr z hz0 hz1 s
    have e : M.p s * (mkA z hz0 hz1).commit s *
      (-M.c * (1 - B'.μ BCommit.none) + M.β * (mkA z hz0 hz1).reveal s *
        ∑ σ, B'.μ (BCommit.guess σ) * B'.fire σ (M.σA s) * (M.q * M.PtB σ (M.σA s) s - M.f))
      = M.p s * (mkA z hz0 hz1).commit s * (-M.c * (1 - B'.μ BCommit.none)) +
        M.β * M.p s * ((mkA z hz0 hz1).commit s * (mkA z hz0 hz1).reveal s) *
          ∑ σ, B'.μ (BCommit.guess σ) * B'.fire σ (M.σA s) * (M.q * M.PtB σ (M.σA s) s - M.f) := by ring
    rw [e, hcr, Finset.mul_sum, Finset.mul_sum]
    show _ + _ = M.p s * (z s 1 + z s 2) * _ + _
    congr 1
    refine Finset.sum_congr rfl fun σ _ => by ring
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm,
    ← Finset.sum_mul]
  ring


theorem payB_eq (M : Model S Msg) (y : BP Msg → ℝ) (hy0 : ∀ b, 0 ≤ y b) (hy1 : ∑ b, y b = 1)
    (z : S → Fin 3 → ℝ) (hz0 : ∀ s a, 0 ≤ z s a) (hz1 : ∀ s, ∑ a, z s a = 1) :
    M.payoffB (mkA z hz0 hz1) (mkB y hy0 hy1) = ∑ b, y b * wBs M z b := by
  rw [payB_expand]
  have hmu : ∀ σ s, (mkB y hy0 hy1).μ (BCommit.guess σ) * (mkB y hy0 hy1).fire σ (M.σA s) =
      ∑ F : Msg → Bool, y (some (some (σ, F))) * (if F (M.σA s) then 1 else 0) :=
    fun σ s => mkB_mu_fire y hy0 hy1 σ (M.σA s)
  simp only [hmu]
  have hnone : (mkB y hy0 hy1).μ BCommit.none = y none := rfl
  rw [hnone]
  have key : ∀ σ, ∑ s, M.p s * z s 2 * (∑ F : Msg → Bool, y (some (some (σ, F))) * (if F (M.σA s) then 1 else 0)) *
        (M.q * M.PtB σ (M.σA s) s - M.f) =
      ∑ F : Msg → Bool, y (some (some (σ, F))) * ∑ s, M.p s * z s 2 *
        (if F (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0) := by
    intro σ
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun F _ => Finset.sum_congr rfl fun s _ => ?_
    split_ifs <;> ring
  simp only [key]
  rw [sum_BP] at hy1
  rw [sum_BP]
  simp only [wBs]
  have hT : ∀ σ, ∑ F : Msg → Bool, y (some (some (σ, F))) * (-M.c * ∑ s, M.p s * (z s 1 + z s 2) +
      M.β * ∑ s, M.p s * z s 2 * (if F (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0)) =
      (-M.c * ∑ s, M.p s * (z s 1 + z s 2)) * ∑ F : Msg → Bool, y (some (some (σ, F))) +
      M.β * ∑ F : Msg → Bool, y (some (some (σ, F))) * ∑ s, M.p s * z s 2 *
        (if F (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0) := by
    intro σ
    have e : ∀ F : Msg → Bool, y (some (some (σ, F))) * (-M.c * ∑ s, M.p s * (z s 1 + z s 2) +
      M.β * ∑ s, M.p s * z s 2 * (if F (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0)) =
      (-M.c * ∑ s, M.p s * (z s 1 + z s 2)) * y (some (some (σ, F))) +
      M.β * (y (some (some (σ, F))) * ∑ s, M.p s * z s 2 *
        (if F (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0)) := fun F => by ring
    rw [Finset.sum_congr rfl fun F _ => e F, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  simp only [hT]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linear_combination (M.c * ∑ s, M.p s * (z s 1 + z s 2)) * hy1


open Classical in
noncomputable def Fstar (M : Model S Msg) (σ : Msg) : Msg → Bool :=
  fun m => decide (∃ s, M.σA s = m ∧ M.f < M.q * M.PtB σ m s)

theorem Fstar_spec (M : Model S Msg) (σ : Msg) (s : S) :
    Fstar M σ (M.σA s) = true ↔ M.f < M.q * M.PtB σ (M.σA s) s := by
  simp only [Fstar, decide_eq_true_eq]
  constructor
  · rintro ⟨s', h, hlt⟩
    have := M.σA_injective h
    subst this
    exact hlt
  · intro h; exact ⟨s, rfl, h⟩

theorem B_bound (M : Model S Msg) (z : S → Fin 3 → ℝ) (hz0 : ∀ s a, 0 ≤ z s a)
    (hz1 : ∀ s, ∑ a, z s a = 1) (B' : StratB Msg) :
    M.payoffB (mkA z hz0 hz1) B' ≤ B'.μ BCommit.none * wBs M z none +
      B'.μ BCommit.clone * wBs M z (some none) +
      ∑ σ, B'.μ (BCommit.guess σ) * wBs M z (some (some (σ, Fstar M σ))) := by
  rw [payB_expand]
  have hsum := B'.μ_sum
  rw [sum_BCommit] at hsum
  simp only [wBs]
  have hper : ∀ σ, ∑ s, M.p s * z s 2 * (B'.μ (BCommit.guess σ) * B'.fire σ (M.σA s)) *
        (M.q * M.PtB σ (M.σA s) s - M.f) ≤
      B'.μ (BCommit.guess σ) * ∑ s, M.p s * z s 2 *
        (if Fstar M σ (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0) := by
    intro σ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hf := B'.fire_mem σ (M.σA s)
    have hμ := B'.μ_nonneg (BCommit.guess σ)
    have hp := M.p_nonneg s
    have hz : 0 ≤ z s 2 := hz0 s 2
    have hk : B'.fire σ (M.σA s) * (M.q * M.PtB σ (M.σA s) s - M.f) ≤
        (if Fstar M σ (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0) := by
      by_cases h : Fstar M σ (M.σA s) = true
      · rw [if_pos h]
        have := (Fstar_spec M σ s).mp h
        nlinarith [hf.1, hf.2]
      · rw [if_neg h]
        have : ¬ M.f < M.q * M.PtB σ (M.σA s) s := fun hh => h ((Fstar_spec M σ s).mpr hh)
        exact mul_nonpos_of_nonneg_of_nonpos hf.1 (by linarith)
    have := mul_le_mul_of_nonneg_left hk (mul_nonneg (mul_nonneg hp hz) hμ)
    calc M.p s * z s 2 * (B'.μ (BCommit.guess σ) * B'.fire σ (M.σA s)) *
          (M.q * M.PtB σ (M.σA s) s - M.f)
        = (M.p s * z s 2 * B'.μ (BCommit.guess σ)) * (B'.fire σ (M.σA s) *
          (M.q * M.PtB σ (M.σA s) s - M.f)) := by ring
      _ ≤ (M.p s * z s 2 * B'.μ (BCommit.guess σ)) * (if Fstar M σ (M.σA s) then
          (M.q * M.PtB σ (M.σA s) s - M.f) else 0) := this
      _ = _ := by ring
  have h2 : ∑ σ, ∑ s, M.p s * z s 2 * (B'.μ (BCommit.guess σ) * B'.fire σ (M.σA s)) *
        (M.q * M.PtB σ (M.σA s) s - M.f) ≤
      ∑ σ, B'.μ (BCommit.guess σ) * ∑ s, M.p s * z s 2 *
        (if Fstar M σ (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0) :=
    Finset.sum_le_sum fun σ _ => hper σ
  have hβ := M.β_nonneg
  have e : ∑ σ, B'.μ (BCommit.guess σ) * (-M.c * ∑ s, M.p s * (z s 1 + z s 2) +
      M.β * ∑ s, M.p s * z s 2 * (if Fstar M σ (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0))
      = (-M.c * ∑ s, M.p s * (z s 1 + z s 2)) * ∑ σ, B'.μ (BCommit.guess σ) +
        M.β * ∑ σ, B'.μ (BCommit.guess σ) * ∑ s, M.p s * z s 2 *
          (if Fstar M σ (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0) := by
    have e1 : ∀ σ, B'.μ (BCommit.guess σ) * (-M.c * ∑ s, M.p s * (z s 1 + z s 2) +
      M.β * ∑ s, M.p s * z s 2 * (if Fstar M σ (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0))
      = (-M.c * ∑ s, M.p s * (z s 1 + z s 2)) * B'.μ (BCommit.guess σ) +
        M.β * (B'.μ (BCommit.guess σ) * ∑ s, M.p s * z s 2 *
          (if Fstar M σ (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0)) := fun σ => by ring
    rw [Finset.sum_congr rfl fun σ _ => e1 σ, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [e]
  have := mul_le_mul_of_nonneg_left h2 hβ
  have e2 : (-M.c * ∑ s, M.p s * (z s 1 + z s 2)) * (1 - B'.μ BCommit.none) =
      B'.μ BCommit.clone * (-M.c * ∑ s, M.p s * (z s 1 + z s 2)) +
      (-M.c * ∑ s, M.p s * (z s 1 + z s 2)) * ∑ σ, B'.μ (BCommit.guess σ) := by
    have : 1 - B'.μ BCommit.none = B'.μ BCommit.clone + ∑ σ, B'.μ (BCommit.guess σ) := by linarith
    rw [this]; ring
  linarith [this, e2]

theorem equilibrium_exists' (M : Model S Msg) :
    ∃ (A : StratA S) (B : StratB Msg), M.IsEquilibrium A B := by
  obtain ⟨x, hx0, hx1, hxN⟩ := nashGen (PT S Msg) (wGame M) (wGame_cont M)
  set y : BP Msg → ℝ := x none with hy
  set z : S → Fin 3 → ℝ := fun s => x (some s) with hz
  have hy0 : ∀ b, 0 ≤ y b := fun b => hx0 none b
  have hy1 : ∑ b, y b = 1 := hx1 none
  have hz0 : ∀ s a, 0 ≤ z s a := fun s a => hx0 (some s) a
  have hz1 : ∀ s, ∑ a, z s a = 1 := fun s => hx1 (some s)
  have hNA : ∀ s a, wAs M y s a ≤ ∑ b, z s b * wAs M y s b := fun s a => hxN (some s) a
  have hNB : ∀ b, wBs M z b ≤ ∑ b', y b' * wBs M z b' := fun b => hxN none b
  refine ⟨mkA z hz0 hz1, mkB y hy0 hy1, A_opt M y hy0 hy1 z hz0 hz1 hNA, fun B' => ?_⟩
  rw [payB_eq]
  refine (B_bound M z hz0 hz1 B').trans ?_
  have hsum := B'.μ_sum
  rw [sum_BCommit] at hsum
  set cur := ∑ b', y b' * wBs M z b'
  have h1 := mul_le_mul_of_nonneg_left (hNB none) (B'.μ_nonneg BCommit.none)
  have h2 := mul_le_mul_of_nonneg_left (hNB (some none)) (B'.μ_nonneg BCommit.clone)
  have h3 : ∑ σ, B'.μ (BCommit.guess σ) * wBs M z (some (some (σ, Fstar M σ))) ≤
      ∑ σ, B'.μ (BCommit.guess σ) * cur :=
    Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hNB _) (B'.μ_nonneg _)
  rw [← Finset.sum_mul] at h3
  have e3 : (B'.μ BCommit.none + B'.μ BCommit.clone + ∑ σ, B'.μ (BCommit.guess σ)) * cur = cur := by
    rw [hsum]; ring
  linarith [h1, h2, h3, e3]


theorem sends_iff_act (M : Model S Msg) (s : S) : M.sends s ↔ M.c < M.β * (M.PA s - M.c) := by
  have hi := M.interval s
  have hPA : M.PA s = M.PtA (M.σA s) s := rfl
  unfold Model.sends
  constructor
  · intro h
    rcases hi with h1 | h1
    · rw [← hPA] at h1; linarith
    · rw [← hPA] at h1; exact h1
  · intro h
    by_contra hc
    push Not at hc
    have : M.β * (M.PA s - M.c) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos M.β_nonneg (by linarith)
    linarith [M.c_pos]

theorem threat_nonneg (M : Model S Msg) (B : StratB Msg) (m : Msg) : 0 ≤ B.threat m :=
  Finset.sum_nonneg fun σ _ => mul_nonneg (B.μ_nonneg _) (B.fire_mem σ m).1

theorem threat_le_one (M : Model S Msg) (B : StratB Msg) (m : Msg) : B.threat m ≤ 1 := by
  have hsum := B.μ_sum
  rw [sum_BCommit] at hsum
  have h1 : B.threat m ≤ ∑ σ, B.μ (BCommit.guess σ) :=
    Finset.sum_le_sum fun σ _ => mul_le_of_le_one_right (B.μ_nonneg _) (B.fire_mem σ m).2
  have := B.μ_nonneg BCommit.none
  have := B.μ_nonneg BCommit.clone
  linarith

theorem payB_expand_gen (M : Model S Msg) (A : StratA S) (B' : StratB Msg) :
    M.payoffB A B' =
      -M.c * (∑ s, M.p s * A.commit s) * (1 - B'.μ BCommit.none) +
      M.β * ∑ σ, ∑ s, M.p s * (A.commit s * A.reveal s) *
        (B'.μ (BCommit.guess σ) * B'.fire σ (M.σA s)) * (M.q * M.PtB σ (M.σA s) s - M.f) := by
  unfold Model.payoffB
  have h : ∀ s, M.p s * A.commit s *
      (-M.c * (1 - B'.μ BCommit.none) + M.β * A.reveal s *
        ∑ σ, B'.μ (BCommit.guess σ) * B'.fire σ (M.σA s) * (M.q * M.PtB σ (M.σA s) s - M.f))
      = M.p s * A.commit s * (-M.c * (1 - B'.μ BCommit.none)) +
        M.β * ∑ σ, M.p s * (A.commit s * A.reveal s) * (B'.μ (BCommit.guess σ) * B'.fire σ (M.σA s)) *
          (M.q * M.PtB σ (M.σA s) s - M.f) := by
    intro s
    have e : M.p s * A.commit s *
      (-M.c * (1 - B'.μ BCommit.none) + M.β * A.reveal s *
        ∑ σ, B'.μ (BCommit.guess σ) * B'.fire σ (M.σA s) * (M.q * M.PtB σ (M.σA s) s - M.f))
      = M.p s * A.commit s * (-M.c * (1 - B'.μ BCommit.none)) +
        M.β * M.p s * (A.commit s * A.reveal s) *
          ∑ σ, B'.μ (BCommit.guess σ) * B'.fire σ (M.σA s) * (M.q * M.PtB σ (M.σA s) s - M.f) := by ring
    rw [e]
    congr 1
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun σ _ => by ring
  rw [Finset.sum_congr rfl fun s _ => h s, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_comm,
    ← Finset.sum_mul]
  ring

theorem B_bound_gen (M : Model S Msg) (A : StratA S) (B' : StratB Msg) :
    M.payoffB A B' ≤ B'.μ BCommit.clone * (-M.c * ∑ s, M.p s * A.commit s) +
      ∑ σ, B'.μ (BCommit.guess σ) * (-M.c * ∑ s, M.p s * A.commit s +
        M.β * ∑ s, M.p s * (A.commit s * A.reveal s) *
          (if Fstar M σ (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0)) := by
  rw [payB_expand_gen]
  have hsum := B'.μ_sum
  rw [sum_BCommit] at hsum
  have hcr : ∀ s, 0 ≤ A.commit s * A.reveal s := fun s =>
    mul_nonneg (A.commit_mem s).1 (A.reveal_mem s).1
  have hper : ∀ σ, ∑ s, M.p s * (A.commit s * A.reveal s) * (B'.μ (BCommit.guess σ) * B'.fire σ (M.σA s)) *
        (M.q * M.PtB σ (M.σA s) s - M.f) ≤
      B'.μ (BCommit.guess σ) * ∑ s, M.p s * (A.commit s * A.reveal s) *
        (if Fstar M σ (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0) := by
    intro σ
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun s _ => ?_
    have hf := B'.fire_mem σ (M.σA s)
    have hμ := B'.μ_nonneg (BCommit.guess σ)
    have hp := M.p_nonneg s
    have hk : B'.fire σ (M.σA s) * (M.q * M.PtB σ (M.σA s) s - M.f) ≤
        (if Fstar M σ (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0) := by
      by_cases h : Fstar M σ (M.σA s) = true
      · rw [if_pos h]
        have := (Fstar_spec M σ s).mp h
        nlinarith [hf.1, hf.2]
      · rw [if_neg h]
        have : ¬ M.f < M.q * M.PtB σ (M.σA s) s := fun hh => h ((Fstar_spec M σ s).mpr hh)
        exact mul_nonpos_of_nonneg_of_nonpos hf.1 (by linarith)
    have := mul_le_mul_of_nonneg_left hk (mul_nonneg (mul_nonneg hp (hcr s)) hμ)
    calc M.p s * (A.commit s * A.reveal s) * (B'.μ (BCommit.guess σ) * B'.fire σ (M.σA s)) *
          (M.q * M.PtB σ (M.σA s) s - M.f)
        = (M.p s * (A.commit s * A.reveal s) * B'.μ (BCommit.guess σ)) * (B'.fire σ (M.σA s) *
          (M.q * M.PtB σ (M.σA s) s - M.f)) := by ring
      _ ≤ (M.p s * (A.commit s * A.reveal s) * B'.μ (BCommit.guess σ)) * (if Fstar M σ (M.σA s) then
          (M.q * M.PtB σ (M.σA s) s - M.f) else 0) := this
      _ = _ := by ring
  have h2 := Finset.sum_le_sum fun σ (_ : σ ∈ Finset.univ) => hper σ
  have hβ := M.β_nonneg
  have e : ∑ σ, B'.μ (BCommit.guess σ) * (-M.c * ∑ s, M.p s * A.commit s +
      M.β * ∑ s, M.p s * (A.commit s * A.reveal s) *
        (if Fstar M σ (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0))
      = (-M.c * ∑ s, M.p s * A.commit s) * ∑ σ, B'.μ (BCommit.guess σ) +
        M.β * ∑ σ, B'.μ (BCommit.guess σ) * ∑ s, M.p s * (A.commit s * A.reveal s) *
          (if Fstar M σ (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0) := by
    have e1 : ∀ σ, B'.μ (BCommit.guess σ) * (-M.c * ∑ s, M.p s * A.commit s +
      M.β * ∑ s, M.p s * (A.commit s * A.reveal s) *
        (if Fstar M σ (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0))
      = (-M.c * ∑ s, M.p s * A.commit s) * B'.μ (BCommit.guess σ) +
        M.β * (B'.μ (BCommit.guess σ) * ∑ s, M.p s * (A.commit s * A.reveal s) *
          (if Fstar M σ (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0)) := fun σ => by ring
    rw [Finset.sum_congr rfl fun σ _ => e1 σ, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  rw [e]
  have := mul_le_mul_of_nonneg_left h2 hβ
  have e2 : (-M.c * ∑ s, M.p s * A.commit s) * (1 - B'.μ BCommit.none) =
      B'.μ BCommit.clone * (-M.c * ∑ s, M.p s * A.commit s) +
      (-M.c * ∑ s, M.p s * A.commit s) * ∑ σ, B'.μ (BCommit.guess σ) := by
    have : 1 - B'.μ BCommit.none = B'.μ BCommit.clone + ∑ σ, B'.μ (BCommit.guess σ) := by linarith
    rw [this]; ring
  linarith [this, e2]

open Classical in
theorem beta_N_le (M : Model S Msg) (h : M.β * M.piValue ≤ M.c) (σ : Msg) :
    M.β * (∑ s, M.p s * (if M.sends s then max (M.q * M.PtB σ (M.σA s) s - M.f) 0 else 0)) ≤
      M.c * ∑ s, M.p s * (if M.sends s then (1 : ℝ) else 0) := by
  set N := ∑ s, M.p s * (if M.sends s then max (M.q * M.PtB σ (M.σA s) s - M.f) 0 else 0) with hN
  set K := ∑ s, M.p s * (if M.sends s then (1 : ℝ) else 0) with hK
  have hKnn : 0 ≤ K := Finset.sum_nonneg fun s _ => mul_nonneg (M.p_nonneg s) (by split_ifs <;> norm_num)
  rcases hKnn.eq_or_lt with hK0 | hKpos
  · have hz := (Finset.sum_eq_zero_iff_of_nonneg
      (fun s _ => mul_nonneg (M.p_nonneg s) (by split_ifs <;> norm_num))).mp hK0.symm
    have hN0 : N = 0 := by
      refine Finset.sum_eq_zero fun s _ => ?_
      have := hz s (Finset.mem_univ s)
      by_cases hs : M.sends s
      · simp only [hs, if_true, mul_one] at this
        simp [hs, this]
      · simp [hs]
    rw [hN0, ← hK0]; simp
  · have hle : N / K ≤ M.piValue := by
      unfold Model.piValue
      exact Finset.le_sup' (fun σ : Msg => (∑ s, M.p s * (if M.sends s then max (M.q * M.PtB σ (M.σA s) s - M.f) 0 else 0)) /
        ∑ s, M.p s * (if M.sends s then (1 : ℝ) else 0)) (Finset.mem_univ σ)
    have h1 : N ≤ M.piValue * K := by rwa [div_le_iff₀ hKpos] at hle
    calc M.β * N ≤ M.β * (M.piValue * K) := mul_le_mul_of_nonneg_left h1 M.β_nonneg
      _ = (M.β * M.piValue) * K := by ring
      _ ≤ M.c * K := mul_le_mul_of_nonneg_right h hKnn


open Classical in
noncomputable def Aeq (M : Model S Msg) : StratA S where
  commit s := if M.sends s then 1 else 0
  reveal s := if M.sends s then 1 else 0
  commit_mem s := by split_ifs <;> simp
  reveal_mem s := by split_ifs <;> simp

noncomputable def Beq (M : Model S Msg) : StratB Msg where
  μ o := if o = BCommit.none then 1 else 0
  μ_nonneg o := by split_ifs <;> norm_num
  μ_sum := by rw [sum_BCommit]; simp
  fire σ m := if Fstar M σ m = true then 1 else 0
  fire_mem σ m := by split_ifs <;> simp

theorem Beq_threat (M : Model S Msg) (m : Msg) : (Beq M).threat m = 0 := by
  simp [StratB.threat, Beq]

open Classical in
theorem part2 (M : Model S Msg) (h : M.β * M.piValue ≤ M.c) :
    ∃ (A : StratA S) (B : StratB Msg), M.IsEquilibrium A B ∧
      M.frontRunOnPath A B = 0 ∧ M.threatTotal B = 0 ∧
      (∀ s σ, (M.f < M.q * M.PtB σ (M.σA s) s → B.fire σ (M.σA s) = 1) ∧
        (M.q * M.PtB σ (M.σA s) s < M.f → B.fire σ (M.σA s) = 0)) ∧
      (∀ s, (M.c < (1 - M.q * B.threat (M.σA s)) * M.PA s → A.reveal s = 1) ∧
        ((1 - M.q * B.threat (M.σA s)) * M.PA s < M.c → A.reveal s = 0)) := by
  have hth := Beq_threat M
  refine ⟨Aeq M, Beq M, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · intro A'
    unfold Model.payoffA
    refine Finset.sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ (M.p_nonneg s)
    unfold Model.stateValueA
    rw [hth]
    simp only [mul_zero, sub_zero, one_mul]
    obtain ⟨hx0, hx1⟩ := A'.commit_mem s
    obtain ⟨hy0, hy1⟩ := A'.reveal_mem s
    have hβ := M.β_nonneg
    have hc := M.c_pos
    by_cases hs : M.sends s
    · have hact := (sends_iff_act M s).mp hs
      have hPA : M.c < M.PA s := by
        by_contra hh
        push Not at hh
        have : M.β * (M.PA s - M.c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ (by linarith)
        linarith
      have hV : 0 < -M.c + M.β * (-M.c + M.PA s) := by nlinarith
      have e : (Aeq M).commit s * (-M.c + M.β * ((Aeq M).reveal s * (-M.c + M.PA s))) =
          -M.c + M.β * (-M.c + M.PA s) := by simp [Aeq, hs]
      rw [e]
      have h1 : M.β * (A'.reveal s * (-M.c + M.PA s)) ≤ M.β * (-M.c + M.PA s) :=
        mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by linarith) hy1) hβ
      have h2 := mul_le_mul_of_nonneg_left (add_le_add_left h1 (-M.c)) hx0
      nlinarith
    · have e : (Aeq M).commit s * (-M.c + M.β * ((Aeq M).reveal s * (-M.c + M.PA s))) = 0 := by
        simp [Aeq, hs]
      rw [e]
      have hPA : M.PA s < M.c := by
        by_contra hh; push Not at hh; exact hs hh
      have : M.β * (A'.reveal s * (-M.c + M.PA s)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos hβ (mul_nonpos_of_nonneg_of_nonpos hy0 (by linarith))
      nlinarith
  · intro B'
    have h0 : M.payoffB (Aeq M) (Beq M) = 0 := by
      unfold Model.payoffB
      exact Finset.sum_eq_zero fun s _ => by simp [Beq]
    rw [h0]
    refine (B_bound_gen M (Aeq M) B').trans ?_
    set K := ∑ s, M.p s * (if M.sends s then (1 : ℝ) else 0) with hK
    have hU : ∑ s, M.p s * (Aeq M).commit s = K := rfl
    have hKnn : 0 ≤ K := Finset.sum_nonneg fun s _ => mul_nonneg (M.p_nonneg s) (by split_ifs <;> norm_num)
    have hG : ∀ σ, ∑ s, M.p s * ((Aeq M).commit s * (Aeq M).reveal s) *
        (if Fstar M σ (M.σA s) then (M.q * M.PtB σ (M.σA s) s - M.f) else 0) =
        ∑ s, M.p s * (if M.sends s then max (M.q * M.PtB σ (M.σA s) s - M.f) 0 else 0) := by
      intro σ
      refine Finset.sum_congr rfl fun s _ => ?_
      by_cases hs : M.sends s
      · simp only [Aeq, hs, if_true, mul_one]
        by_cases hF : Fstar M σ (M.σA s) = true
        · have := (Fstar_spec M σ s).mp hF
          rw [if_pos hF, max_eq_left (by linarith)]
        · have : ¬ M.f < M.q * M.PtB σ (M.σA s) s := fun hh => hF ((Fstar_spec M σ s).mpr hh)
          rw [if_neg hF, max_eq_right (by linarith)]
      · simp [Aeq, hs]
    rw [hU]
    simp only [hG]
    have hc := M.c_pos
    have h1 : B'.μ BCommit.clone * (-M.c * K) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (B'.μ_nonneg _) (by nlinarith)
    have h2 : ∑ σ, B'.μ (BCommit.guess σ) * (-M.c * K + M.β * ∑ s, M.p s *
        (if M.sends s then max (M.q * M.PtB σ (M.σA s) s - M.f) 0 else 0)) ≤ 0 :=
      Finset.sum_nonpos fun σ _ => mul_nonpos_of_nonneg_of_nonpos (B'.μ_nonneg _)
        (by linarith [beta_N_le M h σ])
    linarith
  · simp [Model.frontRunOnPath, hth]
  · simp [Model.threatTotal, hth]
  · intro s σ
    constructor
    · intro hh
      have := (Fstar_spec M σ s).mpr hh
      simp [Beq, this]
    · intro hh
      have : ¬ Fstar M σ (M.σA s) = true := fun h' => by
        have := (Fstar_spec M σ s).mp h'; linarith
      simp [Beq, this]
  · intro s
    rw [hth]
    constructor
    · intro hh
      have : M.sends s := by unfold Model.sends; simp at hh; linarith
      simp [Aeq, this]
    · intro hh
      have : ¬ M.sends s := by unfold Model.sends; simp at hh; push Not; linarith
      simp [Aeq, this]


noncomputable def Bdev (M : Model S Msg) (σ0 : Msg) : StratB Msg where
  μ o := if o = BCommit.guess σ0 then 1 else 0
  μ_nonneg o := by split_ifs <;> norm_num
  μ_sum := by rw [sum_BCommit]; simp
  fire σ m := if Fstar M σ m = true then 1 else 0
  fire_mem σ m := by split_ifs <;> simp

theorem mu_none_le_one (B : StratB Msg) : B.μ BCommit.none ≤ 1 := by
  have hsum := B.μ_sum
  rw [sum_BCommit] at hsum
  have h1 : 0 ≤ ∑ σ, B.μ (BCommit.guess σ) := Finset.sum_nonneg fun σ _ => B.μ_nonneg _
  have := B.μ_nonneg BCommit.clone
  linarith

theorem A_pointwise (M : Model S Msg) (A : StratA S) (B : StratB Msg)
    (hA : ∀ A' : StratA S, M.payoffA A' B ≤ M.payoffA A B) (s : S) (hp : 0 < M.p s)
    (x y : ℝ) (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    M.stateValueA B s x y ≤ M.stateValueA B s (A.commit s) (A.reveal s) := by
  let A' : StratA S :=
    { commit := Function.update A.commit s x
      reveal := Function.update A.reveal s y
      commit_mem := fun s' => by
        by_cases h : s' = s
        · subst h; simpa using hx
        · simpa [Function.update_of_ne h] using A.commit_mem s'
      reveal_mem := fun s' => by
        by_cases h : s' = s
        · subst h; simpa using hy
        · simpa [Function.update_of_ne h] using A.reveal_mem s' }
  have h := hA A'
  unfold Model.payoffA at h
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s), ← Finset.add_sum_erase _ (fun s' => M.p s' * M.stateValueA B s' (A.commit s') (A.reveal s')) (Finset.mem_univ s)] at h
  have hsame : ∑ s' ∈ Finset.univ.erase s, M.p s' * M.stateValueA B s' (A'.commit s') (A'.reveal s') =
      ∑ s' ∈ Finset.univ.erase s, M.p s' * M.stateValueA B s' (A.commit s') (A.reveal s') := by
    refine Finset.sum_congr rfl fun s' hs' => ?_
    have : s' ≠ s := Finset.ne_of_mem_erase hs'
    simp [A', Function.update_of_ne this]
  rw [hsame] at h
  have h2 : M.p s * M.stateValueA B s (A'.commit s) (A'.reveal s) ≤
      M.p s * M.stateValueA B s (A.commit s) (A.reveal s) := by linarith
  have h3 := le_of_mul_le_mul_left h2 hp
  simpa [A'] using h3

open Classical in
theorem part3 (M : Model S Msg) (hc : M.c < M.β * M.piValue) (A : StratA S) (B : StratB Msg)
    (hE : M.IsEquilibrium A B) : 0 < M.threatTotal B := by
  by_contra hneg
  push Not at hneg
  have hnn : ∀ s, 0 ≤ M.p s * (if M.sends s then B.threat (M.σA s) else 0) := fun s =>
    mul_nonneg (M.p_nonneg s) (by split_ifs; exact threat_nonneg M B _; exact le_refl _)
  have hz : ∀ s, M.p s * (if M.sends s then B.threat (M.σA s) else 0) = 0 := by
    have h0 : M.threatTotal B = 0 := le_antisymm hneg (Finset.sum_nonneg fun s _ => hnn s)
    exact fun s => (Finset.sum_eq_zero_iff_of_nonneg (fun s _ => hnn s)).mp h0 s (Finset.mem_univ s)
  have hT0 : ∀ s, M.sends s → 0 < M.p s → B.threat (M.σA s) = 0 := by
    intro s hs hp
    have := hz s
    simp only [hs, if_true] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h hp.ne'
    · exact h
  have hβ := M.β_nonneg
  have hcpos := M.c_pos
  -- A's behavior at states of positive probability
  have hSends : ∀ s, M.sends s → 0 < M.p s → A.commit s = 1 ∧ A.reveal s = 1 := by
    intro s hs hp
    have ht := hT0 s hs hp
    have hact := (sends_iff_act M s).mp hs
    have hPA : M.c < M.PA s := by
      by_contra hh
      push Not at hh
      have : M.β * (M.PA s - M.c) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hβ (by linarith)
      linarith
    have hV : 0 < -M.c + M.β * (-M.c + M.PA s) := by nlinarith
    have hopt := A_pointwise M A B hE.1 s hp 1 1 ⟨by norm_num, le_refl _⟩ ⟨by norm_num, le_refl _⟩
    unfold Model.stateValueA at hopt
    rw [ht] at hopt
    simp only [mul_zero, sub_zero, one_mul, mul_one] at hopt
    obtain ⟨hx0, hx1⟩ := A.commit_mem s
    obtain ⟨hy0, hy1⟩ := A.reveal_mem s
    have hW : 0 < -M.c + M.PA s := by linarith
    have h1 : M.β * (A.reveal s * (-M.c + M.PA s)) ≤ M.β * (-M.c + M.PA s) :=
      mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hW.le hy1) hβ
    have h2 := mul_le_mul_of_nonneg_left (add_le_add_left h1 (-M.c)) hx0
    have hx : A.commit s = 1 := by nlinarith
    refine ⟨hx, ?_⟩
    rw [hx] at hopt
    have hβW : 0 < M.β * (-M.c + M.PA s) := by linarith
    have : M.β * (-M.c + M.PA s) ≤ M.β * (A.reveal s * (-M.c + M.PA s)) := by linarith
    have h3 : (-M.c + M.PA s) * M.β ≤ (-M.c + M.PA s) * M.β * A.reveal s := by nlinarith
    have : 1 ≤ A.reveal s := by
      by_contra hlt; push Not at hlt
      have hpos : 0 < (-M.c + M.PA s) * M.β := by nlinarith
      nlinarith
    linarith
  have hNo : ∀ s, ¬ M.sends s → 0 < M.p s → A.commit s = 0 := by
    intro s hs hp
    have hPA : M.PA s < M.c := by
      by_contra hh; push Not at hh; exact hs hh
    have hopt := A_pointwise M A B hE.1 s hp 0 0 ⟨le_refl _, by norm_num⟩ ⟨le_refl _, by norm_num⟩
    unfold Model.stateValueA at hopt
    simp only [zero_mul, mul_zero, add_zero, zero_add] at hopt
    obtain ⟨hx0, hx1⟩ := A.commit_mem s
    obtain ⟨hy0, hy1⟩ := A.reveal_mem s
    have ht0 := threat_nonneg M B (M.σA s)
    have ht1 := threat_le_one M B (M.σA s)
    have hqt0 : 0 ≤ M.q * B.threat (M.σA s) := mul_nonneg M.q_nonneg ht0
    have hqt1 : M.q * B.threat (M.σA s) ≤ 1 := by
      calc M.q * B.threat (M.σA s) ≤ 1 * 1 := mul_le_mul M.q_le_one ht1 ht0 zero_le_one
        _ = 1 := by norm_num
    have hlt : (1 - M.q * B.threat (M.σA s)) * M.PA s < M.c := by
      rcases le_or_gt 0 (M.PA s) with h | h
      · nlinarith
      · nlinarith
    have hin : M.β * (A.reveal s * (-M.c + (1 - M.q * B.threat (M.σA s)) * M.PA s)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hβ (mul_nonpos_of_nonneg_of_nonpos hy0 (by linarith))
    have hneg' : -M.c + M.β * (A.reveal s * (-M.c + (1 - M.q * B.threat (M.σA s)) * M.PA s)) < 0 := by
      linarith
    by_contra hne
    have : 0 < A.commit s := lt_of_le_of_ne hx0 (Ne.symm hne)
    nlinarith
  -- B's payoff against A is at most 0
  have hB0 : M.payoffB A B ≤ 0 := by
    unfold Model.payoffB
    refine Finset.sum_nonpos fun s _ => ?_
    rcases (M.p_nonneg s).eq_or_lt with hp | hp
    · rw [← hp]; simp
    · by_cases hs : M.sends s
      · have ht := hT0 s hs hp
        have hmu : ∀ σ, B.μ (BCommit.guess σ) * B.fire σ (M.σA s) = 0 := by
          have h := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => mul_nonneg (B.μ_nonneg (BCommit.guess σ))
            (B.fire_mem σ (M.σA s)).1)).mp ht
          exact fun σ => h σ (Finset.mem_univ σ)
        have hinner : ∑ σ, B.μ (BCommit.guess σ) * B.fire σ (M.σA s) *
            (M.q * M.PtB σ (M.σA s) s - M.f) = 0 :=
          Finset.sum_eq_zero fun σ _ => by rw [hmu σ]; ring
        rw [hinner]
        have h1 := mu_none_le_one B
        have h2 := (A.commit_mem s).1
        have h3 : -M.c * (1 - B.μ BCommit.none) ≤ 0 := by nlinarith
        have : M.p s * A.commit s * (-M.c * (1 - B.μ BCommit.none) + M.β * A.reveal s * 0) ≤ 0 := by
          rw [mul_zero, add_zero]
          exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hp.le h2) h3
        exact this
      · rw [hNo s hs hp]; simp
  -- B has a profitable deviation
  set K := ∑ s, M.p s * (if M.sends s then (1 : ℝ) else 0) with hK
  have hKnn : 0 ≤ K := Finset.sum_nonneg fun s _ => mul_nonneg (M.p_nonneg s) (by split_ifs <;> norm_num)
  obtain ⟨σ0, -, hσ0⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty (α := Msg))
    (fun σ : Msg => (∑ s, M.p s * (if M.sends s then max (M.q * M.PtB σ (M.σA s) s - M.f) 0 else 0)) /
      ∑ s, M.p s * (if M.sends s then (1 : ℝ) else 0))
  have hpi : M.piValue = (∑ s, M.p s * (if M.sends s then max (M.q * M.PtB σ0 (M.σA s) s - M.f) 0 else 0)) / K := hσ0
  set N := ∑ s, M.p s * (if M.sends s then max (M.q * M.PtB σ0 (M.σA s) s - M.f) 0 else 0) with hN
  have hKpos : 0 < K := by
    rcases hKnn.eq_or_lt with h | h
    · exfalso
      rw [← h, div_zero] at hpi
      rw [hpi] at hc; simp at hc; linarith
    · exact h
  have hNK : N = M.piValue * K := by rw [hpi]; field_simp
  have hU : ∑ s, M.p s * A.commit s = K := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rcases (M.p_nonneg s).eq_or_lt with hp | hp
    · rw [← hp]; simp
    · by_cases hs : M.sends s
      · rw [(hSends s hs hp).1]; simp [hs]
      · rw [hNo s hs hp]; simp [hs]
  have hG : ∑ σ, ∑ s, M.p s * (A.commit s * A.reveal s) *
      ((Bdev M σ0).μ (BCommit.guess σ) * (Bdev M σ0).fire σ (M.σA s)) * (M.q * M.PtB σ (M.σA s) s - M.f) = N := by
    rw [Finset.sum_eq_single σ0]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rcases (M.p_nonneg s).eq_or_lt with hp | hp
      · rw [← hp]; simp
      · by_cases hs : M.sends s
        · obtain ⟨h1, h2⟩ := hSends s hs hp
          simp only [Bdev, h1, h2, hs, if_true, mul_one, one_mul]
          by_cases hF : Fstar M σ0 (M.σA s) = true
          · have := (Fstar_spec M σ0 s).mp hF
            rw [if_pos hF, max_eq_left (by linarith)]; ring
          · have : ¬ M.f < M.q * M.PtB σ0 (M.σA s) s := fun hh => hF ((Fstar_spec M σ0 s).mpr hh)
            rw [if_neg hF, max_eq_right (by linarith)]; ring
        · rw [hNo s hs hp]; simp [hs]
    · intro σ _ hne
      refine Finset.sum_eq_zero fun s _ => ?_
      simp [Bdev, hne]
    · intro h; exact absurd (Finset.mem_univ σ0) h
  have hdev := hE.2 (Bdev M σ0)
  rw [payB_expand_gen, hU, hG] at hdev
  have hnone : (Bdev M σ0).μ BCommit.none = 0 := by simp [Bdev]
  rw [hnone, hNK] at hdev
  nlinarith

end Game
end CommitFrontRun

open CommitFrontRun in
theorem solution {S Msg : Type} [Fintype S] [DecidableEq S] [Nonempty S]
    [Fintype Msg] [DecidableEq Msg] [Nonempty Msg] (M : Model S Msg) :
    (∃ (A : StratA S) (B : StratB Msg), M.IsEquilibrium A B) ∧
      (M.β * M.piValue ≤ M.c →
        ∃ (A : StratA S) (B : StratB Msg), M.IsEquilibrium A B ∧
          M.frontRunOnPath A B = 0 ∧ M.threatTotal B = 0 ∧
          (∀ s σ, (M.f < M.q * M.PtB σ (M.σA s) s → B.fire σ (M.σA s) = 1) ∧
            (M.q * M.PtB σ (M.σA s) s < M.f → B.fire σ (M.σA s) = 0)) ∧
          (∀ s, (M.c < (1 - M.q * B.threat (M.σA s)) * M.PA s → A.reveal s = 1) ∧
            ((1 - M.q * B.threat (M.σA s)) * M.PA s < M.c → A.reveal s = 0))) ∧
      (M.c < M.β * M.piValue →
        ∀ (A : StratA S) (B : StratB Msg), M.IsEquilibrium A B → 0 < M.threatTotal B) :=
  ⟨equilibrium_exists' M, fun h => part2 M h, fun h A B hE => part3 M h A B hE⟩
