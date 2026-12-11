-- Prove2me | solution 1 for PNPMission.rounding_exists
-- status  : ACCEPTED   (prove)
-- author  : @intro_user0204
-- created : 2026-12-11T12:00:10.713721+00:00
-- url     : https://prove2.me/submissions/e414ad7b-8712-4870-8da0-bc8290bf1f09

import Mathlib
import Definitions.hex_94.hex_29.Def_PNP_ThmMain_Defs
import Definitions.hex_8c.hex_4c.Def_PNPMission_Instances
import Definitions.hex_ee.hex_f1.Def_PNPMission_BHPZRelaxation
import Definitions.hex_c7.hex_72.Def_PNPMission_SDP_SdpZwickBridge
import Definitions.hex_88.hex_17.Def_ConvexOptAlg_GoemansWilliamson_Defs
import Theorems.hex_31.hex_bc.Thm_ConvexOptAlg_GoemansWilliamson_lemma_6_12

open PNP.Gadget PNP.Semantics
open PNPMission PNPMission.BHPZLink
open MeasureTheory ProbabilityTheory

namespace PNPMission.BHPZLink.RoundingScratch

open ConvexOptAlg.GoemansWilliamson

variable {m : ℕ}

/-- The variable name of occurrence `p`. -/
def nu (Ψ : Fin m → Clause ℕ) (p : Fin (3 * m)) : ℕ := (occVars Ψ).getD p.val 0

/-- `j`-th occurrence of clause `i`. -/
def occAt (i : Fin m) (j : Fin 3) : Fin (3 * m) := ⟨3 * i.val + j.val, by have := i.isLt; omega⟩

@[simp] lemma occAt_val (i : Fin m) (j : Fin 3) : (occAt i j).val = 3 * i.val + j.val := rfl

lemma nu_occAt_zero (Ψ : Fin m → Clause ℕ) (i : Fin m) : nu Ψ (occAt i 0) = (Ψ i).1.1 := by
  have h := (SdpRepair.occName Ψ i).1
  simpa [nu, occAt] using h

lemma nu_occAt_one (Ψ : Fin m → Clause ℕ) (i : Fin m) : nu Ψ (occAt i 1) = (Ψ i).2.1.1 := by
  have h := (SdpRepair.occName Ψ i).2.1
  have e : (occAt i 1).val = 3 * i.val + 1 := rfl
  simp only [nu, e]
  exact h

lemma nu_occAt_two (Ψ : Fin m → Clause ℕ) (i : Fin m) : nu Ψ (occAt i 2) = (Ψ i).2.2.1 := by
  have h := (SdpRepair.occName Ψ i).2.2
  have e : (occAt i 2).val = 3 * i.val + 2 := rfl
  simp only [nu, e]
  exact h

/-- sign of a literal: `b (x ^^ s) = litSign s * b x`. -/
def litSign (s : Bool) : ℝ := if s then -1 else 1

lemma boolSign_xor (x s : Bool) :
    (if (x ^^ s) then (1:ℝ) else -1) = litSign s * (if x then (1:ℝ) else -1) := by
  cases x <;> cases s <;> norm_num [litSign]

/-- The sign of an if-then-else pattern. -/
lemma ite_sign_of_eq (s t : Bool) :
    ((if s = t then (1:ℝ) else -1)) = litSign s * litSign t := by
  cases s <;> cases t <;> norm_num [litSign]

@[simp] lemma sgn_eq_one (r : ℝ) : sgn r = 1 ↔ 0 ≤ r := by
  by_cases h : 0 ≤ r
  · simp [ConvexOptAlg.GoemansWilliamson.sgn, h]
  · simp only [ConvexOptAlg.GoemansWilliamson.sgn, h, iff_false]
    norm_num

lemma sgn_eq_or (r : ℝ) : sgn r = 1 ∨ sgn r = -1 := by
  by_cases h : 0 ≤ r
  · exact Or.inl (by simp [ConvexOptAlg.GoemansWilliamson.sgn, h])
  · exact Or.inr (by simp [ConvexOptAlg.GoemansWilliamson.sgn, h])

lemma sgn_mul_self (r : ℝ) : sgn r * sgn r = 1 := by
  by_cases h : 0 ≤ r
  · simp [ConvexOptAlg.GoemansWilliamson.sgn, h]
  · simp [ConvexOptAlg.GoemansWilliamson.sgn, h]

/-- The real cast of `X`. -/
noncomputable def Xr (X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ) : Matrix (Fin (3 * m)) (Fin (3 * m)) ℝ :=
  X.map (fun q : ℚ => (q : ℝ))

/-- The rotated covariance matrix. -/
noncomputable def Mmat (Ψ : Fin m → Clause ℕ) (X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ) :
    Matrix (Fin (3 * m)) (Fin (3 * m)) ℝ :=
  PNPMission.Zwick.rotate (979/1000) (nu Ψ) (Xr X)

/-- The sign vector of a Gaussian sample. -/
noncomputable def z (g : EuclideanSpace ℝ (Fin (3 * m))) (p : Fin (3 * m)) : ℝ := sgn (g p)

/-- First pair term of the `i`-th clause. -/
noncomputable def clauseA (Ψ : Fin m → Clause ℕ) (i : Fin m)
    (g : EuclideanSpace ℝ (Fin (3 * m))) : ℝ :=
  (if (Ψ i).1.2 = (Ψ i).2.1.2 then (1:ℝ) else -1) * (z g (occAt i 0) * z g (occAt i 1))

/-- Second pair term of the `i`-th clause. -/
noncomputable def clauseB (Ψ : Fin m → Clause ℕ) (i : Fin m)
    (g : EuclideanSpace ℝ (Fin (3 * m))) : ℝ :=
  (if (Ψ i).2.1.2 = (Ψ i).2.2.2 then (1:ℝ) else -1) * (z g (occAt i 1) * z g (occAt i 2))

/-- Third pair term of the `i`-th clause. -/
noncomputable def clauseC (Ψ : Fin m → Clause ℕ) (i : Fin m)
    (g : EuclideanSpace ℝ (Fin (3 * m))) : ℝ :=
  (if (Ψ i).2.2.2 = (Ψ i).1.2 then (1:ℝ) else -1) * (z g (occAt i 2) * z g (occAt i 0))

/-- The real NAE value of the `i`-th clause of the rounded sign vector. -/
noncomputable def clauseG (Ψ : Fin m → Clause ℕ) (i : Fin m)
    (g : EuclideanSpace ℝ (Fin (3 * m))) : ℝ :=
  (3 - clauseA Ψ i g - clauseB Ψ i g - clauseC Ψ i g) / 4

/-- Total rounded NAE value. -/
noncomputable def totalG (Ψ : Fin m → Clause ℕ) (g : EuclideanSpace ℝ (Fin (3 * m))) : ℝ :=
  ∑ i, clauseG Ψ i g

end PNPMission.BHPZLink.RoundingScratch

namespace PNPMission.BHPZLink.RoundingScratch

variable {m : ℕ} (Ψ : Fin m → Clause ℕ) (X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ)

@[simp] lemma Xr_apply (p q : Fin (3 * m)) : Xr X p q = (X p q : ℝ) := rfl

@[simp] lemma Mmat_apply (p q : Fin (3 * m)) :
    Mmat Ψ X p q = (979/1000 : ℝ) * (Xr X p q) + (1 - 979/1000 : ℝ) * (if nu Ψ p = nu Ψ q then 1 else 0) := by
  simp [Mmat, PNPMission.Zwick.rotate, PNPMission.Zwick.noiseKernel_apply]

lemma Mmat_psd (hpsd : (Xr X).PosSemidef) : (Mmat Ψ X).PosSemidef :=
  PNPMission.Zwick.rotate_psd _ _ _ (by norm_num) (by norm_num) hpsd

lemma Mmat_diag (hdiag : ∀ p, X p p = 1) (p : Fin (3 * m)) : Mmat Ψ X p p = 1 :=
  PNPMission.Zwick.rotate_diag _ _ _ (fun p => by simp [Xr, hdiag p]) p

lemma Mmat_same (hsame : ∀ p q : Fin (3 * m),
      (occVars Ψ).getD p.val 0 = (occVars Ψ).getD q.val 0 → X p q = 1)
    (p q : Fin (3 * m)) (h : nu Ψ p = nu Ψ q) : Mmat Ψ X p q = 1 :=
  PNPMission.Zwick.rotate_same _ _ _ _ _ h (by
    rw [Xr_apply]
    exact_mod_cast hsame p q h)

lemma Mmat_diff (p q : Fin (3 * m)) (h : nu Ψ p ≠ nu Ψ q) :
    Mmat Ψ X p q = (979/1000 : ℝ) * (X p q : ℝ) := by
  unfold Mmat
  rw [PNPMission.Zwick.rotate_different _ _ _ _ _ h, Xr_apply]

/-- The probability measure used for rounding. -/
noncomputable def mu (Ψ : Fin m → Clause ℕ) (X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ) :
    Measure (EuclideanSpace ℝ (Fin (3 * m))) :=
  multivariateGaussian 0 (Mmat Ψ X)

instance : IsProbabilityMeasure (mu Ψ X) := by
  unfold mu
  infer_instance

lemma pair_integrable (hpsd : (Xr X).PosSemidef) (hdiag : ∀ p, X p p = 1)
    (p q : Fin (3 * m)) :
    Integrable (fun g : EuclideanSpace ℝ (Fin (3 * m)) => z g p * z g q) (mu Ψ X) :=
  (ConvexOptAlg.GoemansWilliamson.lemma_6_12 (Mmat Ψ X) (Mmat_psd Ψ X hpsd) (Mmat_diag Ψ X hdiag) p q).1

lemma pair_integral (hpsd : (Xr X).PosSemidef) (hdiag : ∀ p, X p p = 1)
    (p q : Fin (3 * m)) :
    ∫ g, z g p * z g q ∂(mu Ψ X) = 2 / Real.pi * Real.arcsin (Mmat Ψ X p q) :=
  (ConvexOptAlg.GoemansWilliamson.lemma_6_12 (Mmat Ψ X) (Mmat_psd Ψ X hpsd) (Mmat_diag Ψ X hdiag) p q).2

end PNPMission.BHPZLink.RoundingScratch

namespace PNPMission.BHPZLink.RoundingScratch

open MeasureTheory

theorem measureReal_univ_eq_one {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] : μ.real (Set.univ : Set α) = 1 := by
  simp [Measure.real]

/-- Linearity of the Bochner integral for the NAE clause shape. -/
theorem integral_three_sub {α : Type*} [MeasurableSpace α] (μ : Measure α)
    [IsProbabilityMeasure μ] (A B C : α → ℝ)
    (hA : Integrable A μ) (hB : Integrable B μ) (hC : Integrable C μ) :
    ∫ x, (3 - A x - B x - C x) / 4 ∂μ
      = (3 - ∫ x, A x ∂μ - ∫ x, B x ∂μ - ∫ x, C x ∂μ) / 4 := by
  have hAB : Integrable (fun x => 3 - A x - B x) μ :=
    ((integrable_const (3:ℝ)).sub hA).sub hB
  have hABC : Integrable (fun x => 3 - A x - B x - C x) μ := hAB.sub hC
  have h3A : Integrable (fun x => 3 - A x) μ := (integrable_const (3:ℝ)).sub hA
  rw [integral_div,
    integral_sub (f := fun x => 3 - A x - B x) (g := C) hAB hC,
    integral_sub (f := fun x => 3 - A x) (g := B) h3A hB,
    integral_sub (f := fun _ => (3:ℝ)) (g := A) (integrable_const (3:ℝ)) hA,
    integral_const]
  rw [measureReal_univ_eq_one]
  simp

end PNPMission.BHPZLink.RoundingScratch

namespace PNPMission.BHPZLink.RoundingScratch

variable {m : ℕ} (Ψ : Fin m → Clause ℕ) (X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ)

lemma ext_eq (a b : ℕ) (ha : a < 3 * m) (hb : b < 3 * m) :
    ext X a b = X ⟨a, ha⟩ ⟨b, hb⟩ := by
  unfold ext
  rw [dif_pos ⟨ha, hb⟩]

lemma corrA_eq (i : Fin m) :
    corrA X i.val (Ψ i) =
      (if (Ψ i).1.2 = (Ψ i).2.1.2 then (1:ℚ) else -1) * X (occAt i 0) (occAt i 1) := by
  have h0 : 3 * i.val < 3 * m := by omega
  have h1 : 3 * i.val + 1 < 3 * m := by omega
  unfold corrA occCorr
  rw [ext_eq X (3 * i.val) (3 * i.val + 1) h0 h1]
  have e0 : (⟨3 * i.val, h0⟩ : Fin (3 * m)) = occAt i 0 := Fin.ext (by simp [occAt])
  have e1 : (⟨3 * i.val + 1, h1⟩ : Fin (3 * m)) = occAt i 1 := Fin.ext (by simp [occAt])
  rw [e0, e1]

lemma corrB_eq (i : Fin m) :
    corrB X i.val (Ψ i) =
      (if (Ψ i).2.1.2 = (Ψ i).2.2.2 then (1:ℚ) else -1) * X (occAt i 1) (occAt i 2) := by
  have h1 : 3 * i.val + 1 < 3 * m := by omega
  have h2 : 3 * i.val + 2 < 3 * m := by omega
  unfold corrB occCorr
  rw [ext_eq X (3 * i.val + 1) (3 * i.val + 2) h1 h2]
  have e1 : (⟨3 * i.val + 1, h1⟩ : Fin (3 * m)) = occAt i 1 := Fin.ext (by simp [occAt])
  have e2 : (⟨3 * i.val + 2, h2⟩ : Fin (3 * m)) = occAt i 2 := Fin.ext (by simp [occAt])
  rw [e1, e2]

lemma corrD_eq (i : Fin m) :
    corrD X i.val (Ψ i) =
      (if (Ψ i).2.2.2 = (Ψ i).1.2 then (1:ℚ) else -1) * X (occAt i 2) (occAt i 0) := by
  have h2 : 3 * i.val + 2 < 3 * m := by omega
  have h0 : 3 * i.val < 3 * m := by omega
  unfold corrD occCorr
  rw [ext_eq X (3 * i.val + 2) (3 * i.val) h2 h0]
  have e2 : (⟨3 * i.val + 2, h2⟩ : Fin (3 * m)) = occAt i 2 := Fin.ext (by simp [occAt])
  have e0 : (⟨3 * i.val, h0⟩ : Fin (3 * m)) = occAt i 0 := Fin.ext (by simp [occAt])
  rw [e2, e0]

lemma eps_mul_arcsin (ε x : ℝ) (hε : ε = 1 ∨ ε = -1) :
    ε * (2 / Real.pi * Real.arcsin x) = 2 / Real.pi * Real.arcsin (ε * x) := by
  rcases hε with h | h <;> subst h
  · ring_nf
  · rw [show (-1:ℝ) * x = -x by ring, Real.arcsin_neg]; ring_nf

end PNPMission.BHPZLink.RoundingScratch

namespace PNPMission.BHPZLink.RoundingScratch

variable {m : ℕ} (Ψ : Fin m → Clause ℕ) (X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ)

lemma nu_ne_01 (hd : ∀ i, Distinct (Ψ i)) (i : Fin m) :
    nu Ψ (occAt i 0) ≠ nu Ψ (occAt i 1) := by
  rw [nu_occAt_zero, nu_occAt_one]; exact (hd i).1

lemma nu_ne_12 (hd : ∀ i, Distinct (Ψ i)) (i : Fin m) :
    nu Ψ (occAt i 1) ≠ nu Ψ (occAt i 2) := by
  rw [nu_occAt_one, nu_occAt_two]; exact (hd i).2.2

lemma nu_ne_20 (hd : ∀ i, Distinct (Ψ i)) (i : Fin m) :
    nu Ψ (occAt i 2) ≠ nu Ψ (occAt i 0) := by
  rw [nu_occAt_two, nu_occAt_zero]; exact fun h => (hd i).2.1 h.symm

lemma eps01_ne (i : Fin m) :
    (if (Ψ i).1.2 = (Ψ i).2.1.2 then (1:ℝ) else -1) = 1 ∨
      (if (Ψ i).1.2 = (Ψ i).2.1.2 then (1:ℝ) else -1) = -1 := by
  by_cases h : (Ψ i).1.2 = (Ψ i).2.1.2 <;> simp [h]

lemma eps12_ne (i : Fin m) :
    (if (Ψ i).2.1.2 = (Ψ i).2.2.2 then (1:ℝ) else -1) = 1 ∨
      (if (Ψ i).2.1.2 = (Ψ i).2.2.2 then (1:ℝ) else -1) = -1 := by
  by_cases h : (Ψ i).2.1.2 = (Ψ i).2.2.2 <;> simp [h]

lemma eps20_ne (i : Fin m) :
    (if (Ψ i).2.2.2 = (Ψ i).1.2 then (1:ℝ) else -1) = 1 ∨
      (if (Ψ i).2.2.2 = (Ψ i).1.2 then (1:ℝ) else -1) = -1 := by
  by_cases h : (Ψ i).2.2.2 = (Ψ i).1.2 <;> simp [h]

lemma Mmat_corrA (hd : ∀ i, Distinct (Ψ i)) (i : Fin m) :
    (if (Ψ i).1.2 = (Ψ i).2.1.2 then (1:ℝ) else -1) * Mmat Ψ X (occAt i 0) (occAt i 1)
      = (979/1000 : ℝ) * ((corrA X i.val (Ψ i)) : ℝ) := by
  rw [Mmat_diff Ψ X _ _ (nu_ne_01 Ψ hd i), corrA_eq]
  by_cases hs : (Ψ i).1.2 = (Ψ i).2.1.2 <;> simp [hs]

lemma Mmat_corrB (hd : ∀ i, Distinct (Ψ i)) (i : Fin m) :
    (if (Ψ i).2.1.2 = (Ψ i).2.2.2 then (1:ℝ) else -1) * Mmat Ψ X (occAt i 1) (occAt i 2)
      = (979/1000 : ℝ) * ((corrB X i.val (Ψ i)) : ℝ) := by
  rw [Mmat_diff Ψ X _ _ (nu_ne_12 Ψ hd i), corrB_eq]
  by_cases hs : (Ψ i).2.1.2 = (Ψ i).2.2.2 <;> simp [hs]

lemma Mmat_corrD (hd : ∀ i, Distinct (Ψ i)) (i : Fin m) :
    (if (Ψ i).2.2.2 = (Ψ i).1.2 then (1:ℝ) else -1) * Mmat Ψ X (occAt i 2) (occAt i 0)
      = (979/1000 : ℝ) * ((corrD X i.val (Ψ i)) : ℝ) := by
  rw [Mmat_diff Ψ X _ _ (nu_ne_20 Ψ hd i), corrD_eq]
  by_cases hs : (Ψ i).2.2.2 = (Ψ i).1.2 <;> simp [hs]

end PNPMission.BHPZLink.RoundingScratch

namespace PNPMission.BHPZLink.RoundingScratch

variable {m : ℕ} (Ψ : Fin m → Clause ℕ) (X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ)

lemma integral_clauseA (hpsd : (Xr X).PosSemidef) (hdiag : ∀ p, X p p = 1)
    (hd : ∀ i, Distinct (Ψ i)) (i : Fin m) :
    ∫ g, clauseA Ψ i g ∂(mu Ψ X) =
      2 / Real.pi * Real.arcsin ((979/1000 : ℝ) * ((corrA X i.val (Ψ i)) : ℝ)) := by
  unfold clauseA
  rw [integral_const_mul, pair_integral Ψ X hpsd hdiag (occAt i 0) (occAt i 1)]
  rw [eps_mul_arcsin _ _ (eps01_ne Ψ i), Mmat_corrA Ψ X hd i]

lemma integral_clauseB (hpsd : (Xr X).PosSemidef) (hdiag : ∀ p, X p p = 1)
    (hd : ∀ i, Distinct (Ψ i)) (i : Fin m) :
    ∫ g, clauseB Ψ i g ∂(mu Ψ X) =
      2 / Real.pi * Real.arcsin ((979/1000 : ℝ) * ((corrB X i.val (Ψ i)) : ℝ)) := by
  unfold clauseB
  rw [integral_const_mul, pair_integral Ψ X hpsd hdiag (occAt i 1) (occAt i 2)]
  rw [eps_mul_arcsin _ _ (eps12_ne Ψ i), Mmat_corrB Ψ X hd i]

lemma integral_clauseC (hpsd : (Xr X).PosSemidef) (hdiag : ∀ p, X p p = 1)
    (hd : ∀ i, Distinct (Ψ i)) (i : Fin m) :
    ∫ g, clauseC Ψ i g ∂(mu Ψ X) =
      2 / Real.pi * Real.arcsin ((979/1000 : ℝ) * ((corrD X i.val (Ψ i)) : ℝ)) := by
  unfold clauseC
  rw [integral_const_mul, pair_integral Ψ X hpsd hdiag (occAt i 2) (occAt i 0)]
  rw [eps_mul_arcsin _ _ (eps20_ne Ψ i), Mmat_corrD Ψ X hd i]

lemma int_clauseA (hpsd : (Xr X).PosSemidef) (hdiag : ∀ p, X p p = 1)
    (i : Fin m) : Integrable (clauseA Ψ i) (mu Ψ X) := by
  have h := pair_integrable Ψ X hpsd hdiag (occAt i 0) (occAt i 1)
  unfold clauseA
  exact h.const_mul _

lemma int_clauseB (hpsd : (Xr X).PosSemidef) (hdiag : ∀ p, X p p = 1)
    (i : Fin m) : Integrable (clauseB Ψ i) (mu Ψ X) := by
  have h := pair_integrable Ψ X hpsd hdiag (occAt i 1) (occAt i 2)
  unfold clauseB
  exact h.const_mul _

lemma int_clauseC (hpsd : (Xr X).PosSemidef) (hdiag : ∀ p, X p p = 1)
    (i : Fin m) : Integrable (clauseC Ψ i) (mu Ψ X) := by
  have h := pair_integrable Ψ X hpsd hdiag (occAt i 2) (occAt i 0)
  unfold clauseC
  exact h.const_mul _

lemma integral_clauseG (hpsd : (Xr X).PosSemidef) (hdiag : ∀ p, X p p = 1)
    (hd : ∀ i, Distinct (Ψ i)) (i : Fin m) :
    ∫ g, clauseG Ψ i g ∂(mu Ψ X) = analyticClause X i.val (Ψ i) := by
  unfold clauseG
  rw [integral_three_sub (mu Ψ X) (clauseA Ψ i) (clauseB Ψ i) (clauseC Ψ i)
    (int_clauseA Ψ X hpsd hdiag i) (int_clauseB Ψ X hpsd hdiag i) (int_clauseC Ψ X hpsd hdiag i)]
  rw [integral_clauseA Ψ X hpsd hdiag hd i, integral_clauseB Ψ X hpsd hdiag hd i,
    integral_clauseC Ψ X hpsd hdiag hd i]
  unfold analyticClause PNPMission.Zwick.roundedScore
  rw [Real.arccos_eq_pi_div_two_sub_arcsin, Real.arccos_eq_pi_div_two_sub_arcsin,
    Real.arccos_eq_pi_div_two_sub_arcsin]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp
  ring_nf

end PNPMission.BHPZLink.RoundingScratch

namespace PNPMission.BHPZLink.RoundingScratch

variable {m : ℕ} (Ψ : Fin m → Clause ℕ) (X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ)

/-- Boolean sign of a `±1` real. -/
def bs (t : Bool) : ℝ := if t then 1 else -1

/-- Boolean occurrence value: `true` iff the sign is `+1`. -/
noncomputable def tauOf {m : ℕ} (g : EuclideanSpace ℝ (Fin (3 * m))) (p : Fin (3 * m)) : Bool :=
  decide (z g p = 1)

/-- The global assignment induced by a Gaussian sample via first occurrences. -/
noncomputable def sigmaOf (Ψ : Fin m → Clause ℕ) (g : EuclideanSpace ℝ (Fin (3 * m))) : ℕ → Bool :=
  fun v => if h : v ∈ occVars Ψ then
    tauOf g ⟨(occVars Ψ).idxOf v, by
      simpa only [SdpRepair.occVars_length] using List.idxOf_lt_length_of_mem h⟩
  else false

lemma bs_tauOf (g : EuclideanSpace ℝ (Fin (3 * m))) (p : Fin (3 * m)) :
    bs (tauOf g p) = z g p := by
  unfold tauOf bs z
  rcases sgn_eq_or (g p) with h | h
  · rw [h]; norm_num
  · rw [h]; norm_num

lemma tauOf_congr (g : EuclideanSpace ℝ (Fin (3 * m))) {p q : Fin (3 * m)}
    (h : z g p = z g q) : tauOf g p = tauOf g q := by
  simp [tauOf, h]

lemma sigmaOf_nu (g : EuclideanSpace ℝ (Fin (3 * m)))
    (hg : ∀ p, z g p = z g (SdpRepair.canonicalIndex Ψ p)) (p : Fin (3 * m)) :
    sigmaOf Ψ g (nu Ψ p) = tauOf g p := by
  have hmem : nu Ψ p ∈ occVars Ψ := SdpRepair.occName_mem Ψ p
  have hcanon : (⟨(occVars Ψ).idxOf (nu Ψ p), by
      simpa only [SdpRepair.occVars_length] using List.idxOf_lt_length_of_mem hmem⟩ : Fin (3 * m))
      = SdpRepair.canonicalIndex Ψ p := Fin.ext rfl
  unfold sigmaOf
  rw [dif_pos hmem]
  rw [hcanon]
  exact (tauOf_congr g (hg p)).symm

/-- The Boolean identity relating the NAE clause indicator to pair products. -/
lemma nae_bool_identity (x0 x1 x2 s0 s1 s2 : Bool) :
    (if (x0 ^^ s0) = (x1 ^^ s1) ∧ (x1 ^^ s1) = (x2 ^^ s2) then (0:ℝ) else 1)
      = (3 - (if s0 = s1 then (1:ℝ) else -1) * (bs x0 * bs x1)
           - (if s1 = s2 then (1:ℝ) else -1) * (bs x1 * bs x2)
           - (if s2 = s0 then (1:ℝ) else -1) * (bs x2 * bs x0)) / 4 := by
  cases x0 <;> cases x1 <;> cases x2 <;> cases s0 <;> cases s1 <;> cases s2 <;>
    norm_num [bs]

lemma clauseG_eq_naeClause (g : EuclideanSpace ℝ (Fin (3 * m)))
    (hg : ∀ p, z g p = z g (SdpRepair.canonicalIndex Ψ p)) (i : Fin m) :
    clauseG Ψ i g = (naeClause (sigmaOf Ψ g) (Ψ i) : ℝ) := by
  have h0 : (sigmaOf Ψ g) (nu Ψ (occAt i 0)) = tauOf g (occAt i 0) :=
    sigmaOf_nu Ψ g hg (occAt i 0)
  have h1 : (sigmaOf Ψ g) (nu Ψ (occAt i 1)) = tauOf g (occAt i 1) :=
    sigmaOf_nu Ψ g hg (occAt i 1)
  have h2 : (sigmaOf Ψ g) (nu Ψ (occAt i 2)) = tauOf g (occAt i 2) :=
    sigmaOf_nu Ψ g hg (occAt i 2)
  have lv0 : litVal (sigmaOf Ψ g) (Ψ i).1
      = (tauOf g (occAt i 0) ^^ (Ψ i).1.2) := by
    unfold litVal
    rw [show (Ψ i).1.1 = nu Ψ (occAt i 0) from (nu_occAt_zero Ψ i).symm, h0]
  have lv1 : litVal (sigmaOf Ψ g) (Ψ i).2.1
      = (tauOf g (occAt i 1) ^^ (Ψ i).2.1.2) := by
    unfold litVal
    rw [show (Ψ i).2.1.1 = nu Ψ (occAt i 1) from (nu_occAt_one Ψ i).symm, h1]
  have lv2 : litVal (sigmaOf Ψ g) (Ψ i).2.2
      = (tauOf g (occAt i 2) ^^ (Ψ i).2.2.2) := by
    unfold litVal
    rw [show (Ψ i).2.2.1 = nu Ψ (occAt i 2) from (nu_occAt_two Ψ i).symm, h2]
  have hz0 : z g (occAt i 0) = bs (tauOf g (occAt i 0)) := (bs_tauOf g (occAt i 0)).symm
  have hz1 : z g (occAt i 1) = bs (tauOf g (occAt i 1)) := (bs_tauOf g (occAt i 1)).symm
  have hz2 : z g (occAt i 2) = bs (tauOf g (occAt i 2)) := (bs_tauOf g (occAt i 2)).symm
  unfold naeClause clauseG clauseA clauseB clauseC
  rw [lv0, lv1, lv2, hz0, hz1, hz2]
  push_cast
  exact (nae_bool_identity (tauOf g (occAt i 0)) (tauOf g (occAt i 1)) (tauOf g (occAt i 2))
    (Ψ i).1.2 (Ψ i).2.1.2 (Ψ i).2.2.2).symm

lemma totalG_eq_naeVal (g : EuclideanSpace ℝ (Fin (3 * m)))
    (hg : ∀ p, z g p = z g (SdpRepair.canonicalIndex Ψ p)) :
    totalG Ψ g = (naeVal Ψ (sigmaOf Ψ g) : ℝ) := by
  unfold totalG naeVal
  rw [Nat.cast_sum]
  exact Finset.sum_congr rfl fun i _ => clauseG_eq_naeClause Ψ g hg i

end PNPMission.BHPZLink.RoundingScratch

namespace PNPMission.BHPZLink.RoundingScratch

variable {m : ℕ} (Ψ : Fin m → Clause ℕ) (X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ)

lemma int_clauseG (hpsd : (Xr X).PosSemidef) (hdiag : ∀ p, X p p = 1) (i : Fin m) :
    Integrable (clauseG Ψ i) (mu Ψ X) := by
  unfold clauseG
  have h3A : Integrable (fun g => 3 - clauseA Ψ i g) (mu Ψ X) :=
    (integrable_const (3:ℝ)).sub (int_clauseA Ψ X hpsd hdiag i)
  have h3AB : Integrable (fun g => 3 - clauseA Ψ i g - clauseB Ψ i g) (mu Ψ X) :=
    h3A.sub (int_clauseB Ψ X hpsd hdiag i)
  have h3ABC : Integrable (fun g => 3 - clauseA Ψ i g - clauseB Ψ i g - clauseC Ψ i g) (mu Ψ X) :=
    h3AB.sub (int_clauseC Ψ X hpsd hdiag i)
  simpa [div_eq_mul_inv] using h3ABC.mul_const ((4:ℝ)⁻¹)

lemma integral_totalG (hpsd : (Xr X).PosSemidef) (hdiag : ∀ p, X p p = 1)
    (hd : ∀ i, Distinct (Ψ i)) :
    ∫ g, totalG Ψ g ∂(mu Ψ X) = analyticValue X Ψ := by
  unfold totalG analyticValue
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun i _ => integral_clauseG Ψ X hpsd hdiag hd i
  · intro i _
    exact int_clauseG Ψ X hpsd hdiag i

/-- Almost-sure sign agreement for occurrences of the same variable. -/
lemma ae_z_eq_of_M_one (hpsd : (Xr X).PosSemidef) (hdiag : ∀ p, X p p = 1)
    (p q : Fin (3 * m)) (hpq : Mmat Ψ X p q = 1) :
    ∀ᵐ g ∂(mu Ψ X), z g p = z g q := by
  have hint := pair_integrable Ψ X hpsd hdiag p q
  have hint1 : ∫ g, z g p * z g q ∂(mu Ψ X) = 1 := by
    rw [pair_integral Ψ X hpsd hdiag p q, hpq, Real.arcsin_one]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    field_simp
  have hfint : Integrable (fun g => 1 - z g p * z g q) (mu Ψ X) :=
    (integrable_const (1:ℝ)).sub hint
  have hfnonneg : ∀ g, 0 ≤ 1 - z g p * z g q := by
    intro g
    rcases sgn_eq_or (g p) with h1 | h1 <;> rcases sgn_eq_or (g q) with h2 | h2 <;>
      simp [z, h1, h2]
  have hfzero : ∫ g, (1 - z g p * z g q) ∂(mu Ψ X) = 0 := by
    rw [integral_sub (integrable_const (1:ℝ)) hint, integral_const, measureReal_univ_eq_one,
      hint1]
    ring
  have hae : (fun g => 1 - z g p * z g q) =ᵐ[mu Ψ X] 0 :=
    (integral_eq_zero_iff_of_nonneg hfnonneg hfint).mp hfzero
  refine hae.mono ?_
  intro g hg
  have hzprod : z g p * z g q = 1 := by
    have : 1 - z g p * z g q = 0 := hg
    linarith
  have hzp : z g p ≠ 0 := by
    rcases sgn_eq_or (g p) with h | h <;> simp [z, h]
  have hsq : z g p * z g p = 1 := sgn_mul_self (g p)
  have hEq : z g p * z g q = z g p * z g p := by rw [hzprod, hsq]
  exact (mul_left_cancel₀ hzp hEq).symm

lemma canonicalIndex_nu (p : Fin (3 * m)) :
    nu Ψ (SdpRepair.canonicalIndex Ψ p) = nu Ψ p := by
  change (occVars Ψ).getD ((occVars Ψ).idxOf ((occVars Ψ).getD p.val 0)) 0 = _
  rw [List.getD_eq_getElem?_getD, List.getElem?_idxOf (SdpRepair.occName_mem Ψ p)]
  rfl

lemma ae_consistent (hpsd : (Xr X).PosSemidef) (hdiag : ∀ p, X p p = 1)
    (hsame : ∀ p q : Fin (3 * m),
      (occVars Ψ).getD p.val 0 = (occVars Ψ).getD q.val 0 → X p q = 1) :
    ∀ᵐ g ∂(mu Ψ X), ∀ p, z g p = z g (SdpRepair.canonicalIndex Ψ p) := by
  rw [Filter.eventually_all]
  intro p
  apply ae_z_eq_of_M_one Ψ X hpsd hdiag p (SdpRepair.canonicalIndex Ψ p)
  apply Mmat_same Ψ X hsame
  exact (canonicalIndex_nu Ψ p).symm

/-- The set of inconsistent samples is null. -/
lemma measure_bad_zero (hpsd : (Xr X).PosSemidef) (hdiag : ∀ p, X p p = 1)
    (hsame : ∀ p q : Fin (3 * m),
      (occVars Ψ).getD p.val 0 = (occVars Ψ).getD q.val 0 → X p q = 1) :
    (mu Ψ X) {g | ¬ ∀ p, z g p = z g (SdpRepair.canonicalIndex Ψ p)} = 0 :=
  ae_iff.mp (ae_consistent Ψ X hpsd hdiag hsame)

end PNPMission.BHPZLink.RoundingScratch

namespace PNPMission.BHPZLink.RoundingScratch

variable {m : ℕ} (Ψ : Fin m → Clause ℕ) (X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ)

lemma int_totalG (hpsd : (Xr X).PosSemidef) (hdiag : ∀ p, X p p = 1) :
    Integrable (totalG Ψ) (mu Ψ X) := by
  unfold totalG
  exact integrable_finsetSum _ fun i _ => int_clauseG Ψ X hpsd hdiag i

/-- The probabilistic-method core: the analytic value is at most some rounded NAE value. -/
theorem analyticValue_le_naeVal_aux (hd : ∀ i, Distinct (Ψ i))
    (hpsd : (Xr X).PosSemidef) (hdiag : ∀ p, X p p = 1)
    (hsame : ∀ p q : Fin (3 * m),
      (occVars Ψ).getD p.val 0 = (occVars Ψ).getD q.val 0 → X p q = 1) :
    ∃ σ : ℕ → Bool, analyticValue X Ψ ≤ (naeVal Ψ σ : ℝ) := by
  obtain ⟨g, hgnot, hle⟩ :=
    MeasureTheory.exists_notMem_null_integral_le (μ := mu Ψ X)
      (N := {g | ¬ ∀ p, z g p = z g (SdpRepair.canonicalIndex Ψ p)})
      (int_totalG Ψ X hpsd hdiag) (measure_bad_zero Ψ X hpsd hdiag hsame)
  refine ⟨sigmaOf Ψ g, ?_⟩
  have hg : ∀ p, z g p = z g (SdpRepair.canonicalIndex Ψ p) := by
    simpa using hgnot
  have h1 : ∫ g, totalG Ψ g ∂(mu Ψ X) = analyticValue X Ψ :=
    integral_totalG Ψ X hpsd hdiag hd
  calc analyticValue X Ψ = ∫ g, totalG Ψ g ∂(mu Ψ X) := h1.symm
    _ ≤ totalG Ψ g := hle
    _ = (naeVal Ψ (sigmaOf Ψ g) : ℝ) := totalG_eq_naeVal Ψ g hg

end PNPMission.BHPZLink.RoundingScratch

/-- **Main existence theorem.** For every feasible solution of the basic SDP
relaxation of a MAX-NAE-3SAT instance with three distinct variables per clause,
some Boolean assignment attains at least `9086/10000` of the SDP value. -/
theorem solution {m : ℕ} (Ψ : Fin m → Clause ℕ)
    (hd : ∀ i, Distinct (Ψ i))
    (X : Matrix (Fin (3 * m)) (Fin (3 * m)) ℚ) (hX : Feasible X Ψ) :
    ∃ σ : ℕ → Bool,
      (9086 / 10000 : ℚ) * sdpVal X Ψ ≤ (naeVal Ψ σ : ℚ) := by
  obtain ⟨σ, hσ⟩ :=
    PNPMission.BHPZLink.RoundingScratch.analyticValue_le_naeVal_aux Ψ X hd hX.1 hX.2.1 hX.2.2.2
  refine ⟨σ, ?_⟩
  have hA : (9086 / 10000 : ℝ) * (sdpVal X Ψ : ℝ) ≤ analyticValue X Ψ :=
    analyticValue_bound X Ψ hX
  have h : (9086 / 10000 : ℝ) * (sdpVal X Ψ : ℝ) ≤ (naeVal Ψ σ : ℝ) := le_trans hA hσ
  have h' : ((9086 / 10000 : ℚ) * sdpVal X Ψ : ℝ) ≤ (naeVal Ψ σ : ℝ) := by
    push_cast
    exact h
  exact_mod_cast h'
