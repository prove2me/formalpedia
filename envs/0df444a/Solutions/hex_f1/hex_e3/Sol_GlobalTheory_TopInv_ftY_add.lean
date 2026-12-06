-- Prove2me | solution 1 for GlobalTheory.TopInv.ftY_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:36:07.697501+00:00
-- url     : https://prove2.me/submissions/685bd2bd-3108-4db1-a98f-b8aab05219d4

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_27.hex_7d.Thm_GlobalTheory_TopInv_intAt_add_iff
import Theorems.hex_26.hex_cc.Thm_GlobalTheory_TopInv_intAt_div_pow_le
import Theorems.hex_8d.hex_0f.Thm_GlobalTheory_TopInv_intAt_nat
import Theorems.hex_0f.hex_43.Thm_GlobalTheory_TopInv_psi_shift
import Theorems.hex_dd.hex_f3.Thm_GlobalTheory_TopInv_qOf_ne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
variable {X : Fields} {Pr : Primes X} (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ}
  (mu : Tup X.F X.E X.K S) (cst : LocCst X (rowSG Pr sel mu))
open Classical
theorem solution (hc : cst.Ok) (P : rowSG Pr sel mu) (hD : P.1 ∉ Pr.vGs → 2 * cst.M ≤ cst.D P) {n : ℕ}
    (η ζ : Sp X.E n →ₗ[X.E] X.E) (y : Sp X.E n)
    (hζ : ∀ i, IntAt P.1 (ζ (Pi.single i 1) / (qOf P.1 : X.E) ^ cst.B))
    (hy : ∀ i, IntAt P.1 ((qOf P.1 : X.E) ^ (if P.1 ∈ Pr.vGs then 1 else cst.M) * y i)) :
    ftY sel mu cst P (η + ζ) y = ftY sel mu cst P η y := by
  have hq0 := qOf_ne P.1
  have h0 : ∀ i, IntAt P.1 (ζ (Pi.single i 1)) := fun i => by
    simpa using intAt_div_pow_le hq0 (Nat.zero_le _) (hζ i)
  have h1 : ∀ i, IntAt P.1 ((qOf P.1 : X.E) ^ cst.M * ζ (Pi.single i 1)) := fun i => by
    simpa using (intAt_nat (P := P.1) (qOf P.1 ^ cst.M)).mul (h0 i)
  unfold ftY
  have e1 : (∀ i : Fin n, IntAt P.1 ((η + ζ) (Pi.single i 1))) ↔ ∀ i : Fin n, IntAt P.1 (η (Pi.single i 1)) := by
    exact forall_congr' fun i => intAt_add_iff (h0 i)
  have e2 : (∀ i : Fin n, IntAt P.1 ((qOf P.1 : X.E) ^ cst.M * (η + ζ) (Pi.single i 1))) ↔
      ∀ i : Fin n, IntAt P.1 ((qOf P.1 : X.E) ^ cst.M * η (Pi.single i 1)) := by
    refine forall_congr' fun i => ?_
    rw [LinearMap.add_apply, mul_add, intAt_add_iff (h1 i)]
  simp only [e1, e2]
  by_cases hP : P.1 ∈ Pr.vGs
  · simp only [if_pos hP] at hy ⊢
    split_ifs with h
    · exact psi_shift hq0 (cst.psi P) (cst.D P) 0 1 (by simpa using hc.D_pos P) (hc.psi_add P) (hc.psi_int P) η ζ y _
        (by simpa using h) (fun i => intAt_div_pow_le hq0 hc.B_pos (hζ i)) hy
    · rfl
  · simp only [if_neg hP] at hy ⊢
    split_ifs with h
    · rw [psi_shift hq0 (cst.psi P) (cst.D P) cst.M cst.M (by have := hD hP; omega) (hc.psi_add P) (hc.psi_int P) η ζ y _
        h (fun i => intAt_div_pow_le hq0 hc.M_le_B (hζ i)) hy]
    · rfl
