-- Prove2me | solution 1 for IDPDilation.block_value_separable
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:53:43.258836+00:00
-- url     : https://prove2.me/submissions/9404cd77-f47e-4d1a-90e8-06847ec15a3d

import Mathlib
import Definitions.hex_6c.hex_0a.Def_FourBlockIP_FPT_ValueFunctions

open FourBlockIP.FPT

lemma bvs_ereal_sInf_image2_add (S1 S2 : Set EReal) (c1 c2 : ℝ) (h1 : sInf S1 = c1)
    (h2 : sInf S2 = c2) :
    sInf (Set.image2 (· + ·) S1 S2) = ((c1 + c2 : ℝ) : EReal) := by
  apply le_antisymm
  · apply le_of_forall_gt_imp_ge_of_dense
    intro y hy
    induction y using EReal.rec with
    | bot => exact absurd hy (not_lt_bot)
    | top => exact le_top
    | coe y =>
      have hy' : c1 + c2 < y := EReal.coe_lt_coe_iff.mp hy
      set ε := (y - c1 - c2) / 2 with hε
      have hεpos : 0 < ε := by rw [hε]; linarith
      obtain ⟨a, ha, hal⟩ := sInf_lt_iff.mp (show sInf S1 < ((c1 + ε : ℝ) : EReal) by
        rw [h1]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
      obtain ⟨b, hb, hbl⟩ := sInf_lt_iff.mp (show sInf S2 < ((c2 + ε : ℝ) : EReal) by
        rw [h2]; exact EReal.coe_lt_coe_iff.mpr (by linarith))
      have ha1 : (c1 : EReal) ≤ a := h1 ▸ sInf_le ha
      have hb1 : (c2 : EReal) ≤ b := h2 ▸ sInf_le hb
      have hab : sInf (Set.image2 (· + ·) S1 S2) ≤ a + b := sInf_le ⟨a, ha, b, hb, rfl⟩
      refine hab.trans ?_
      induction a using EReal.rec with
      | bot => exact absurd ha1 (by simp)
      | top => exact absurd hal (by simp)
      | coe a =>
        induction b using EReal.rec with
        | bot => exact absurd hb1 (by simp)
        | top => exact absurd hbl (by simp)
        | coe b =>
          have := EReal.coe_lt_coe_iff.mp hal
          have := EReal.coe_lt_coe_iff.mp hbl
          rw [← EReal.coe_add]
          exact EReal.coe_le_coe_iff.mpr (by linarith)
  · apply le_sInf
    rintro v ⟨a, ha, b, hb, rfl⟩
    rw [EReal.coe_add]
    exact add_le_add (h1 ▸ sInf_le ha) (h2 ▸ sInf_le hb)

theorem solution {m1 m2 n1 n2 : ℕ}
    (A1 : Matrix (Fin m1) (Fin n1) ℤ) (A2 : Matrix (Fin m2) (Fin n2) ℤ)
    (A : Matrix (Fin (m1 + m2)) (Fin (n1 + n2)) ℤ)
    (hA11 : ∀ i j, A (Fin.castAdd m2 i) (Fin.castAdd n2 j) = A1 i j)
    (hA12 : ∀ i j, A (Fin.castAdd m2 i) (Fin.natAdd n1 j) = 0)
    (hA21 : ∀ i j, A (Fin.natAdd m1 i) (Fin.castAdd n2 j) = 0)
    (hA22 : ∀ i j, A (Fin.natAdd m1 i) (Fin.natAdd n1 j) = A2 i j)
    (f1 : SepConvexExt n1) (f2 : SepConvexExt n2) (f : SepConvexExt (n1 + n2))
    (hf1 : ∀ j, f.coord (Fin.castAdd n2 j) = f1.coord j)
    (hf2 : ∀ j, f.coord (Fin.natAdd n1 j) = f2.coord j)
    (hfin1 : EverywhereFinite A1 f1) (hfin2 : EverywhereFinite A2 f2)
    (r1 z1 : Fin m1 → ℤ) (r2 z2 : Fin m2 → ℤ) (M : ℕ) :
    valueFn A f (Fin.append r1 r2) M (Fin.append z1 z2) =
      valueFn A1 f1 r1 M z1 + valueFn A2 f2 r2 M z2 := by
  -- reduce to right-hand sides
  have hv : ∀ {m n : ℕ} (B : Matrix (Fin m) (Fin n) ℤ) (g : SepConvexExt n) (r z : Fin m → ℤ),
      valueFn B g r M z = valueFn B g (r + M • z) 0 0 := by
    intro m n B g r z
    unfold valueFn
    simp
  obtain ⟨c1, hc1⟩ := hfin1 (r1 + M • z1)
  obtain ⟨c2, hc2⟩ := hfin2 (r2 + M • z2)
  rw [hv A1, hv A2, hc1, hc2]
  unfold valueFn at hc1 hc2 ⊢
  simp only [zero_smul, add_zero] at hc1 hc2 ⊢
  rw [← EReal.coe_add, ← bvs_ereal_sInf_image2_add _ _ c1 c2 hc1 hc2]
  congr 1
  -- the feasible value set splits
  have hrow1 : ∀ (x : Fin (n1 + n2) → ℤ) (i : Fin m1),
      ∑ j, A (Fin.castAdd m2 i) j * x j = ∑ j, A1 i j * x (Fin.castAdd n2 j) := by
    intro x i
    rw [Fin.sum_univ_add]
    simp [hA11, hA12]
  have hrow2 : ∀ (x : Fin (n1 + n2) → ℤ) (i : Fin m2),
      ∑ j, A (Fin.natAdd m1 i) j * x j = ∑ j, A2 i j * x (Fin.natAdd n1 j) := by
    intro x i
    rw [Fin.sum_univ_add]
    simp [hA21, hA22]
  have heval : ∀ x : Fin (n1 + n2) → ℤ, f.eval (castVec x) =
      f1.eval (castVec (fun j => x (Fin.castAdd n2 j))) +
        f2.eval (castVec (fun j => x (Fin.natAdd n1 j))) := by
    intro x
    unfold SepConvexExt.eval
    rw [Fin.sum_univ_add]
    simp [castVec, hf1, hf2]
  have hsys : ∀ x : Fin (n1 + n2) → ℤ,
      ((fun i => ∑ j, A i j * x j) = Fin.append r1 r2 + M • Fin.append z1 z2) ↔
      ((fun i => ∑ j, A1 i j * x (Fin.castAdd n2 j)) = r1 + M • z1 ∧
        (fun i => ∑ j, A2 i j * x (Fin.natAdd n1 j)) = r2 + M • z2) := by
    intro x
    constructor
    · intro h
      constructor
      · funext i
        have := congrFun h (Fin.castAdd m2 i)
        rw [hrow1] at this
        simpa [Fin.append_left] using this
      · funext i
        have := congrFun h (Fin.natAdd m1 i)
        rw [hrow2] at this
        simpa [Fin.append_right] using this
    · rintro ⟨h1, h2⟩
      funext i
      refine Fin.addCases (fun i => ?_) (fun i => ?_) i
      · rw [hrow1]
        simpa [Fin.append_left] using congrFun h1 i
      · rw [hrow2]
        simpa [Fin.append_right] using congrFun h2 i
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨h1, h2⟩ := (hsys x).1 hx
    exact ⟨_, ⟨_, h1, rfl⟩, _, ⟨_, h2, rfl⟩, (heval x).symm⟩
  · rintro ⟨a, ⟨x1, h1, rfl⟩, b, ⟨x2, h2, rfl⟩, rfl⟩
    refine ⟨Fin.append x1 x2, (hsys _).2 ?_, ?_⟩
    · simpa [Fin.append_left, Fin.append_right] using And.intro h1 h2
    · rw [heval]
      simp [Fin.append_left, Fin.append_right]
