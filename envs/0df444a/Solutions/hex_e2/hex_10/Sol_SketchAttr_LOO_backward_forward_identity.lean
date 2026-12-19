-- Prove2me | solution 1 for SketchAttr.LOO.backward_forward_identity
-- status  : ACCEPTED   (prove)
-- author  : @ichxorya
-- created : 2026-12-18T16:51:28.442907+00:00
-- url     : https://prove2.me/submissions/476d65a6-c7d3-47f3-823b-297d4f1b3f34

import Mathlib
import Definitions.hex_4b.hex_5b.Def_SketchAttr_LOO_Taylor

open SketchAttr.LOO
open scoped ContDiff

theorem P4SK_list_sum {n : ℕ} (F : Vec n → List ℂ)
    (hF : ∀ j : ℕ, ContDiff ℂ ω (fun w => (F w)[j]?.getD 0)) (ps : List ℕ) :
    ContDiff ℂ ω (fun w => (ps.map fun j => (F w)[j]?.getD 0).sum) := by
  induction ps with
  | nil => simpa using (contDiff_const : ContDiff ℂ ω (fun _ : Vec n => (0 : ℂ)))
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    exact (hF p).add ih

theorem P4SK_list_prod {n : ℕ} (F : Vec n → List ℂ)
    (hF : ∀ j : ℕ, ContDiff ℂ ω (fun w => (F w)[j]?.getD 0)) (ps : List ℕ) :
    ContDiff ℂ ω (fun w => (ps.map fun j => (F w)[j]?.getD 0).prod) := by
  induction ps with
  | nil => simpa using (contDiff_const : ContDiff ℂ ω (fun _ : Vec n => (1 : ℂ)))
  | cons p ps ih =>
    simp only [List.map_cons, List.prod_cons]
    exact (hF p).mul ih

theorem P4SK_gate {n : ℕ} (g : Gate n) (F : Vec n → List ℂ)
    (hF : ∀ j : ℕ, ContDiff ℂ ω (fun w => (F w)[j]?.getD 0)) :
    ContDiff ℂ ω (fun w : Vec n => g.eval (R := ℂ) (fun i => w i) (F w)) := by
  cases g with
  | input i =>
    simp only [Gate.eval]
    exact (EuclideanSpace.proj (𝕜 := ℂ) i).contDiff
  | constant z =>
    simp only [Gate.eval]
    exact contDiff_const
  | add ps =>
    simp only [Gate.eval]
    exact P4SK_list_sum F hF ps
  | mul ps =>
    simp only [Gate.eval]
    exact P4SK_list_prod F hF ps

theorem P4SK_fold {n : ℕ} (gs : List (Gate n)) : ∀ (F : Vec n → List ℂ) (L : ℕ),
    (∀ w, (F w).length = L) → (∀ j : ℕ, ContDiff ℂ ω (fun w => (F w)[j]?.getD 0)) →
    ∀ j : ℕ, ContDiff ℂ ω (fun w =>
      (gs.foldl (fun vs g => vs ++ [g.eval (R := ℂ) (fun i => w i) vs]) (F w))[j]?.getD 0) := by
  induction gs with
  | nil => intro F L _ hF j; simpa using hF j
  | cons g gs ih =>
    intro F L hL hF
    simp only [List.foldl_cons]
    apply ih (fun w => F w ++ [g.eval (R := ℂ) (fun i => w i) (F w)]) (L + 1)
    · intro w; simp [hL w]
    · intro j
      rcases lt_trichotomy j L with h | h | h
      · have e : ∀ w, (F w ++ [g.eval (R := ℂ) (fun i => w i) (F w)])[j]? = (F w)[j]? :=
          fun w => List.getElem?_append_left (by rw [hL w]; exact h)
        simp only [e]
        exact hF j
      · subst h
        have e : ∀ w, (F w ++ [g.eval (R := ℂ) (fun i => w i) (F w)])[j]? =
            some (g.eval (R := ℂ) (fun i => w i) (F w)) := by
          intro w
          rw [List.getElem?_append_right (by rw [hL w]), hL w]
          simp
        simp only [e, Option.getD_some]
        exact P4SK_gate g F hF
      · have e : ∀ w, (F w ++ [g.eval (R := ℂ) (fun i => w i) (F w)])[j]? = none := by
          intro w
          rw [List.getElem?_eq_none]
          simp [hL w]; omega
        simp only [e, Option.getD_none]
        exact contDiff_const

theorem P4SK_smooth {n : ℕ} (c : Circuit n 1) : ContDiff ℂ ω (circuitFunction c) := by
  unfold circuitFunction Circuit.scalar Circuit.eval
  simp only
  have := P4SK_fold c.gates (fun _ => []) 0 (fun _ => rfl)
    (fun j => by simpa using (contDiff_const : ContDiff ℂ ω (fun _ : Vec n => (0 : ℂ))))
    (c.output 0).val
  exact this

theorem solution (n : ℕ) (hn : 1 ≤ n) (c : Circuit n 1) (N : ℕ) (hN : 1 ≤ N)
    (g : Vec n) (r : ℕ) (hr : 1 ≤ r) (hrN : r ≤ N) (i : Fin n) :
    sketchCoeff (circuitFunction c) r g i =
      diagonal (slice (taylorTensor (circuitFunction c) r) i) g := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  set f := circuitFunction c with hfdef
  have hf : ContDiff ℂ ω f := P4SK_smooth c
  -- left-hand side
  have hL : sketchCoeff f (m + 1) g i =
      ((Nat.factorial m : ℂ)⁻¹ / ((m + 1 : ℕ) : ℂ)) *
        iteratedFDeriv ℂ (m + 1) f 0 (Fin.cons (basis i) (fun _ => g)) := by
    have e1 : (fun w => SketchAttr.LOO.gradient f w i) =
        (ContinuousLinearMap.apply ℂ ℂ (basis i)) ∘ (fderiv ℂ f) := by
      funext w; simp [SketchAttr.LOO.gradient, basis]
    have hfd : ContDiff ℂ ω (fderiv ℂ f) := hf.fderiv_right (by simp)
    have e2 := ContinuousLinearMap.iteratedFDeriv_comp_left (ContinuousLinearMap.apply ℂ ℂ (basis i))
      hfd.contDiffAt (i := m) (x := (0 : Vec n)) le_top
    have e3 := iteratedFDeriv_succ_apply_right (𝕜 := ℂ) (f := f) (x := (0 : Vec n))
      (Fin.snoc (fun _ : Fin m => g) (basis i))
    simp only [Fin.init_snoc, Fin.snoc_last] at e3
    have e4 := hf.contDiffAt.iteratedFDeriv_comp_perm (x := (0 : Vec n))
      (Fin.cons (basis i) (fun _ : Fin m => g)) (finRotate (m + 1))
    have e5 : (Fin.snoc (fun _ : Fin m => g) (basis i) : Fin (m + 1) → Vec n) =
        (Fin.cons (basis i) (fun _ : Fin m => g)) ∘ (finRotate (m + 1)) :=
      Fin.snoc_eq_cons_rotate _ _
    rw [← e5] at e4
    unfold sketchCoeff
    simp only [PiLp.toLp_apply, WithLp.toLp]
    show _ * (iteratedFDeriv ℂ m (fun w => SketchAttr.LOO.gradient f w i) 0) (fun _ => g) = _
    rw [e1, e2]
    simp only [ContinuousLinearMap.compContinuousMultilinearMap_coe, Function.comp_apply,
      ContinuousLinearMap.apply_apply]
    rw [← e3, e4]
    congr 1
  rw [hL]
  set D := iteratedFDeriv ℂ (m + 1) f 0 with hD
  have hg : g = ∑ k, g k • basis k := by
    ext j
    simp [basis, Pi.single_apply]
  have key : D (Fin.cons (basis i) (fun _ => g)) =
      ∑ j : Fin m → Fin n, (∏ a, g (j a)) * D (fun a => basis ((Fin.cons i j : Fin (m + 1) → Fin n) a)) := by
    rw [← ContinuousMultilinearMap.curryLeft_apply]
    conv_lhs => rw [hg]
    rw [ContinuousMultilinearMap.map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [ContinuousMultilinearMap.map_smul_univ, smul_eq_mul,
      ContinuousMultilinearMap.curryLeft_apply]
    congr 2
    funext a
    refine Fin.cases ?_ (fun b => ?_) a <;> simp
  show _ = ∑ j : Fin m → Fin n,
    ((Nat.factorial (m + 1) : ℂ)⁻¹ * D (fun a => basis ((Fin.cons i j : Fin (m + 1) → Fin n) a))) * ∏ a, g (j a)
  rw [key, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hfac : (Nat.factorial m : ℂ)⁻¹ / ((m + 1 : ℕ) : ℂ) = (Nat.factorial (m + 1) : ℂ)⁻¹ := by
    rw [Nat.factorial_succ]
    push_cast
    field_simp
  rw [hfac]
  ring
