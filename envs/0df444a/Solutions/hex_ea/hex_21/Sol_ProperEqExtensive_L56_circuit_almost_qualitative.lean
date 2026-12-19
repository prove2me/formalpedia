-- Prove2me | solution 1 for ProperEqExtensive.L56.circuit_almost_qualitative
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:50:37.412057+00:00
-- url     : https://prove2.me/submissions/12479c58-1b03-411d-b734-7b7c98c4944a

import Mathlib
import Definitions.hex_4f.hex_8a.Def_ProperEqExtensive_Circuit
import Theorems.hex_0a.hex_65.Thm_ProperEqExtensive_L56_almost_fp_near_limit

namespace ProperEqExtensive.CQA

open ProperEqExtensive Filter Topology

def stepF (inp : ℕ → ℝ) : List ℝ → Gate → List ℝ := fun vals g => vals ++ [g.eval inp vals]

lemma values_eq (C : Circuit) (inp : ℕ → ℝ) : C.values inp = C.gates.foldl (stepF inp) [] := rfl

/-- Gate values only depend on the inputs that appear as input gates. -/
lemma foldl_congr (N : ℕ) (inp inp' : ℕ → ℝ) (hagree : ∀ k, k < N → inp k = inp' k) :
    ∀ (gs : List Gate), (∀ g ∈ gs, ∀ k, g = Gate.input k → k < N) →
      ∀ V, gs.foldl (stepF inp) V = gs.foldl (stepF inp') V := by
  intro gs
  induction gs with
  | nil => intro _ V; rfl
  | cons g gs ih =>
    intro hgs V
    simp only [List.foldl_cons]
    have hg : g.eval inp V = g.eval inp' V := by
      cases g with
      | input k => exact hagree k (hgs _ List.mem_cons_self k rfl)
      | _ => rfl
    rw [show stepF inp V g = stepF inp' V g by simp [stepF, hg]]
    exact ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg')) _

lemma outVal_congr (C : Circuit) (hwf : C.WellFormed) (inp inp' : ℕ → ℝ)
    (hagree : ∀ k, k < C.nIn → inp k = inp' k) (o : ℕ) : C.outVal inp o = C.outVal inp' o := by
  unfold Circuit.outVal
  rw [values_eq, values_eq, foldl_congr C.nIn inp inp' hagree]
  intro g hg k hk
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.1 hg
  exact (hwf.1 i hi).1 k hk

/-- Continuity of all gate values in a continuous family of inputs. -/
lemma foldl_cont {X : Type} [TopologicalSpace X] (f : X → ℕ → ℝ) (hf : ∀ k, Continuous fun x => f x k) :
    ∀ (gs : List Gate) (V : X → List ℝ) (ℓ : ℕ), (∀ x, (V x).length = ℓ) →
      (∀ j, Continuous fun x => (V x).getD j 0) →
      ∀ j, Continuous fun x => (gs.foldl (stepF (f x)) (V x)).getD j 0 := by
  intro gs
  induction gs with
  | nil => intro V ℓ _ hV j; simpa using hV j
  | cons g gs ih =>
    intro V ℓ hlen hV
    simp only [List.foldl_cons]
    apply ih (fun x => stepF (f x) (V x) g) (ℓ + 1)
    · intro x; simp [stepF, hlen x]
    · intro j
      have hev : Continuous fun x => g.eval (f x) (V x) := by
        cases g with
        | input k => exact hf k
        | const q => exact continuous_const
        | add a b => exact (hV a).add (hV b)
        | sub a b => exact (hV a).sub (hV b)
        | mul a b => exact (hV a).mul (hV b)
        | max a b => exact (hV a).max (hV b)
        | min a b => exact (hV a).min (hV b)
      have heq : (fun x => (stepF (f x) (V x) g).getD j 0) = fun x =>
          if j < ℓ then (V x).getD j 0 else if j = ℓ then g.eval (f x) (V x) else 0 := by
        funext x
        simp only [stepF, List.getD_eq_getElem?_getD]
        split_ifs with h1 h2
        · rw [List.getElem?_append_left (by rw [hlen x]; exact h1)]
        · subst h2; rw [List.getElem?_append_right (by rw [hlen x])]; simp [hlen x]
        · rw [List.getElem?_append_right (by rw [hlen x]; omega),
            List.getElem?_eq_none (by simp [hlen x]; omega)]
          rfl
      rw [heq]
      split_ifs
      · exact hV j
      · exact hev
      · exact continuous_const

lemma outVal_cont {X : Type} [TopologicalSpace X] (C : Circuit) (f : X → ℕ → ℝ)
    (hf : ∀ k, Continuous fun x => f x k) (o : ℕ) : Continuous fun x => C.outVal (f x) o := by
  unfold Circuit.outVal
  simp only [values_eq]
  exact foldl_cont f hf C.gates (fun _ => []) 0 (fun _ => rfl) (fun j => by simpa using continuous_const) _

/-- The input assignment `(ε, x)`. -/
noncomputable def inpOf {n : ℕ} (ε : ℝ) (x : Fin n → ℝ) : ℕ → ℝ := fun k =>
  if k = 0 then ε else if h : k - 1 < n then x ⟨k - 1, h⟩ else 0

lemma inpOf_cont {n : ℕ} (ε : ℝ) (k : ℕ) : Continuous fun x : Fin n → ℝ => inpOf ε x k := by
  unfold inpOf
  split_ifs
  · exact continuous_const
  · exact continuous_apply _
  · exact continuous_const

theorem main (F : Circuit) (n : ℕ) (δ : ℝ) (hF : F.HasShape (1 + n) n) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ ε' : ℝ, 0 < ε' ∧
    ∀ v : ℕ → ℝ, (∀ k, 1 ≤ k → k < 1 + n → v k ∈ Set.Icc (0 : ℝ) 1) →
      ∑ o ∈ Finset.range n, (v (1 + o) - F.outVal (Function.update v 0 ε) o) ^ 2 ≤ ε' ^ 2 →
      ∃ w : ℕ → ℝ, ∑ k ∈ Finset.range n, (v (1 + k) - w (1 + k)) ^ 2 ≤ (δ / 2) ^ 2 ∧
        ∀ η : ℝ, 0 < η → ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < η ∧ ∃ v' : ℕ → ℝ,
          (∀ k, 1 ≤ k → k < 1 + n → v' k ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ o, o < n → F.outVal (Function.update v' 0 ε'') o = v' (1 + o)) ∧
          ∑ k ∈ Finset.range n, (w (1 + k) - v' (1 + k)) ^ 2 < η ^ 2 := by
  obtain ⟨hwf, hnIn, -⟩ := hF
  let K : Set (Fin n → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) 1)
  have hK : IsCompact K := isCompact_univ_pi (fun _ => isCompact_Icc)
  let G : ℝ → (Fin n → ℝ) → (Fin n → ℝ) := fun ε x o => F.outVal (inpOf ε x) o
  have hG : ∀ ε : ℝ, 0 < ε → ContinuousOn (G ε) K := fun ε _ =>
    (show Continuous (G ε) from continuous_pi fun o =>
      outVal_cont F (fun x : Fin n → ℝ => inpOf ε x) (inpOf_cont ε) o).continuousOn
  set δs : ℝ := δ / (2 * ((n : ℝ) + 1)) with hδs
  have hδs0 : 0 < δs := by positivity
  obtain ⟨ε₀, hε₀, hmain⟩ := L56.almost_fp_near_limit K hK G hG δs hδs0
  -- agreement of inputs: a fixed point in `ℕ → ℝ` form vs `inpOf`
  have hagree : ∀ (ε : ℝ) (v : ℕ → ℝ) (o : Fin n),
      F.outVal (Function.update v 0 ε) o = G ε (fun k : Fin n => v (1 + k)) o := by
    intro ε v o
    apply outVal_congr F hwf
    intro k hk
    rw [hnIn] at hk
    simp only [inpOf]
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · rw [Function.update_of_ne (by omega), if_neg (by omega), dif_pos (by omega)]
      congr 1; omega
  -- sum of squares vs sup distance
  have hsq : ∀ (a b : Fin n → ℝ) (r : ℝ), dist a b ≤ r →
      ∑ k ∈ Finset.range n, (if h : k < n then a ⟨k, h⟩ - b ⟨k, h⟩ else 0) ^ 2 ≤ n * r ^ 2 := by
    intro a b r hr
    calc _ ≤ ∑ k ∈ Finset.range n, r ^ 2 := by
          apply Finset.sum_le_sum
          intro k hk
          have hk' : k < n := Finset.mem_range.1 hk
          rw [dif_pos hk']
          have h1 : |a ⟨k, hk'⟩ - b ⟨k, hk'⟩| ≤ r := by
            have := dist_le_pi_dist a b ⟨k, hk'⟩
            rw [Real.dist_eq] at this; linarith
          have h0 : 0 ≤ r := le_trans (abs_nonneg _) h1
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h1 2
      _ = n * r ^ 2 := by simp
  refine ⟨ε₀, hε₀, fun ε hε hεle => ?_⟩
  obtain ⟨ε', hε', hnear⟩ := hmain ε hε hεle
  refine ⟨ε', hε', fun v hv hfix => ?_⟩
  set x : Fin n → ℝ := fun k => v (1 + k) with hx
  have hxK : x ∈ K := fun k _ => hv (1 + k) (by omega) (by omega)
  have hxfix : dist (G ε x) x ≤ ε' := by
    rw [dist_pi_le_iff hε'.le]
    intro o
    rw [Real.dist_eq, ← hagree]
    have h1 : (v (1 + (o : ℕ)) - F.outVal (Function.update v 0 ε) o) ^ 2 ≤ ε' ^ 2 :=
      le_trans (Finset.single_le_sum (f := fun o => (v (1 + o) - F.outVal (Function.update v 0 ε) o) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_range.2 o.isLt)) hfix
    have h2 := sq_le_sq.1 h1
    rw [abs_of_pos hε', abs_sub_comm] at h2
    exact h2
  obtain ⟨a, ⟨e, y, he0, helim, hyfix, hylim⟩, hxa⟩ := hnear x hxK hxfix
  let w : ℕ → ℝ := fun k => if h : k - 1 < n then a ⟨k - 1, h⟩ else 0
  have hw : ∀ k (hk : k < n), w (1 + k) = a ⟨k, hk⟩ := by
    intro k hk; simp only [w]; rw [dif_pos (by omega)]; congr 1; ext; simp <;> omega
  have hn1 : (n : ℝ) * δs ^ 2 ≤ (δ / 2) ^ 2 := by
    rw [hδs, div_pow, mul_pow, div_pow]
    have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg δ, mul_nonneg h1 (sq_nonneg δ)]
  refine ⟨w, ?_, fun η hη => ?_⟩
  · calc ∑ k ∈ Finset.range n, (v (1 + k) - w (1 + k)) ^ 2
        = ∑ k ∈ Finset.range n, (if h : k < n then x ⟨k, h⟩ - a ⟨k, h⟩ else 0) ^ 2 := by
          apply Finset.sum_congr rfl; intro k hk
          have hk' := Finset.mem_range.1 hk
          rw [dif_pos hk', hw k hk']
      _ ≤ n * δs ^ 2 := hsq x a δs hxa
      _ ≤ _ := hn1
  · set η' : ℝ := η / ((n : ℝ) + 1) with hη'
    have hη'0 : 0 < η' := by positivity
    obtain ⟨N1, hN1⟩ := (helim.eventually (gt_mem_nhds hη)).exists_forall_of_atTop
    obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.1 hylim) η' hη'0
    set t := max N1 N2
    have het : e t < η := hN1 t (le_max_left _ _)
    have hyt : dist (y t) a < η' := hN2 t (le_max_right _ _)
    let v' : ℕ → ℝ := fun k => if h : k - 1 < n then y t ⟨k - 1, h⟩ else 0
    have hv' : ∀ k (hk : k < n), v' (1 + k) = y t ⟨k, hk⟩ := by
      intro k hk; simp only [v']; rw [dif_pos (by omega)]; congr 1; ext; simp <;> omega
    refine ⟨e t, he0 t, het, v', fun k hk1 hk2 => ?_, fun o ho => ?_, ?_⟩
    · obtain ⟨j, rfl⟩ : ∃ j, k = 1 + j := ⟨k - 1, by omega⟩
      rw [hv' j (by omega)]
      exact (hyfix t).1 _ (Set.mem_univ _)
    · have h1 := hagree (e t) v' ⟨o, ho⟩
      have hfx : (fun k : Fin n => v' (1 + k)) = y t := by
        funext k; exact hv' k k.isLt
      rw [hfx, (hyfix t).2] at h1
      rw [h1, hv' o ho]
    · calc ∑ k ∈ Finset.range n, (w (1 + k) - v' (1 + k)) ^ 2
          = ∑ k ∈ Finset.range n, (if h : k < n then a ⟨k, h⟩ - y t ⟨k, h⟩ else 0) ^ 2 := by
            apply Finset.sum_congr rfl; intro k hk
            have hk' := Finset.mem_range.1 hk
            rw [dif_pos hk', hw k hk', hv' k hk']
        _ ≤ n * η' ^ 2 := hsq a (y t) η' (by rw [dist_comm]; exact hyt.le)
        _ < η ^ 2 := by
            rw [hη', div_pow]
            have h1 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith [sq_pos_of_pos hη, mul_nonneg h1 (sq_nonneg η)]

end ProperEqExtensive.CQA

open ProperEqExtensive in
theorem solution (F : Circuit) (n : ℕ) (δ : ℝ) (hF : F.HasShape (1 + n) n) (hδ : 0 < δ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∃ ε' : ℝ, 0 < ε' ∧
    ∀ v : ℕ → ℝ, (∀ k, 1 ≤ k → k < 1 + n → v k ∈ Set.Icc (0 : ℝ) 1) →
      ∑ o ∈ Finset.range n, (v (1 + o) - F.outVal (Function.update v 0 ε) o) ^ 2 ≤ ε' ^ 2 →
      ∃ w : ℕ → ℝ, ∑ k ∈ Finset.range n, (v (1 + k) - w (1 + k)) ^ 2 ≤ (δ / 2) ^ 2 ∧
        ∀ η : ℝ, 0 < η → ∃ ε'' : ℝ, 0 < ε'' ∧ ε'' < η ∧ ∃ v' : ℕ → ℝ,
          (∀ k, 1 ≤ k → k < 1 + n → v' k ∈ Set.Icc (0 : ℝ) 1) ∧
          (∀ o, o < n → F.outVal (Function.update v' 0 ε'') o = v' (1 + o)) ∧
          ∑ k ∈ Finset.range n, (w (1 + k) - v' (1 + k)) ^ 2 < η ^ 2 :=
  ProperEqExtensive.CQA.main F n δ hF hδ
