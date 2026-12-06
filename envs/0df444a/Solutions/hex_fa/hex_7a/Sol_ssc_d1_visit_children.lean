-- Prove2me | solution 1 for ssc_d1_visit_children
-- status  : ACCEPTED   (prove)
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:56:27.209831+00:00
-- url     : https://prove2.me/submissions/fabf2933-6389-4320-9a0e-1e7c3b86c516

import Definitions.hex_61.hex_d2.Def_SscModeCodes
import Definitions.hex_d6.hex_39.Def_SscModeEnumeration
import Theorems.hex_7c.hex_18.Thm_ssc_d1_coded_children
import Theorems.hex_fa.hex_0b.Thm_ssc_d1_visit_budget_sum


theorem solution {R : Type} [CommSemiring R] {r n : ℕ} {b : Fin r → ℕ} {m : Fin r → Fin r → ℕ}
    (P : Ssc.D1.Rows (R := R) b m) (L : Ssc.D1.SourceForms (R := R) b m)
    (tier : ∀ t s, Fin (m t s) → ℕ) (order : Fin n ≃ Σ t, Ssc.D1.Incoming m t)
    (p : ℕ) (hp : 0 < p) (precision : (2:R)^p = 0) :
    let w := fun t s z => tier t s z+1
    let ts := List.ofFn (fun i => tier (order i).1 (order i).2.1 (order i).2.2)
    Ssc.D1.groupsValue P (fun t s z v => (2:R)^(w t s z)*L t s z v) =
      Ssc.D1.visitExponents (fun acc xs =>
        let code := Ssc.D1.readModeWord p order xs
        acc + (2:R)^(Ssc.D1.codeWeight w code) * Finset.univ.prod (Ssc.D1.codedChild P L code))
        ts (p-1) [] 0 := by
  classical
  let w := fun t s z => tier t s z+1
  let level := fun i : Fin n => tier (order i).1 (order i).2.1 (order i).2.2
  let term := fun code : Ssc.D1.ModeCode m p => (2:R)^(Ssc.D1.codeWeight w code) *
    Finset.univ.prod (Ssc.D1.codedChild P L code)
  let label := fun (x : Fin n → Fin (p+1)) (t : Fin r) (z : Ssc.D1.Incoming m t) =>
    x (order.symm ⟨t,z⟩)
  have cost (x : Fin n → Fin (p+1)) :
      Finset.univ.sum (fun i => (level i+1)*(x i).val) = Ssc.D1.codeWeight w (label x) := by
    let atSlot := fun z : Σ t, Ssc.D1.Incoming m t => w z.1 z.2.1 z.2.2 * (label x z.1 z.2).val
    calc
      _ = Finset.univ.sum atSlot := by
        apply Fintype.sum_equiv order
        intro i
        simp [level,w,label]
      _ = _ := by
        dsimp only [atSlot]
        rw [Fintype.sum_sigma]
        simp_rw [Fintype.sum_sigma]
        exact Finset.sum_comm
  have read (x : Fin n → Fin (p+1)) : Ssc.D1.readModeWord p order (List.ofFn (fun i => (x i).val)) =
      label x := by
    funext t z
    apply Fin.ext
    simp [Ssc.D1.readModeWord,label,(order.symm ⟨t,z⟩).isLt]
  change Ssc.D1.groupsValue P (fun t s z v => (2:R)^(w t s z)*L t s z v) =
    Ssc.D1.visitExponents (fun a xs => a + term (Ssc.D1.readModeWord p order xs))
      (List.ofFn level) (p-1) [] 0
  rw [ssc_d1_coded_children P L w (fun _ _ _ => Nat.succ_pos _) p precision,
    ssc_d1_visit_budget_sum hp level (fun xs => term (Ssc.D1.readModeWord p order xs))]
  symm
  apply Finset.sum_bij (fun x _ => label x)
  · intro x hx
    apply Finset.mem_filter.mpr
    exact ⟨Finset.mem_univ _, (cost x) ▸ (Finset.mem_filter.mp hx).2⟩
  · intro x _ y _ same
    funext i
    have h := congrFun (congrFun same (order i).1) (order i).2
    simpa [label] using h
  · intro code hc
    let x := fun i : Fin n => code (order i).1 (order i).2
    have eq : label x = code := by
      funext t z
      exact congrArg (fun u : Σ t, Ssc.D1.Incoming m t => code u.1 u.2)
        (order.apply_symm_apply ⟨t,z⟩)
    refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩,eq⟩
    rw [cost,eq]
    exact (Finset.mem_filter.mp hc).2
  · intro x _
    rw [read]
