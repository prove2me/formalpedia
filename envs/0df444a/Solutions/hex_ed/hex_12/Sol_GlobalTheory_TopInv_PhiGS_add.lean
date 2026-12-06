-- Prove2me | solution 1 for GlobalTheory.TopInv.PhiGS_add
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T20:40:08.421386+00:00
-- url     : https://prove2.me/submissions/00bbabe4-e75b-4364-8d20-cd1f1038f726

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_2f.hex_c3.Thm_GlobalTheory_TopInv_entB_add
import Theorems.hex_b1.hex_cb.Thm_GlobalTheory_TopInv_entB_int
import Theorems.hex_6b.hex_f2.Thm_GlobalTheory_TopInv_entB_row
import Theorems.hex_27.hex_7d.Thm_GlobalTheory_TopInv_intAt_add_iff
import Theorems.hex_d6.hex_5d.Thm_GlobalTheory_TopInv_intAt_of_div
import Theorems.hex_31.hex_ca.Thm_GlobalTheory_TopInv_intAt_sum_div
import Theorems.hex_09.hex_bb.Thm_GlobalTheory_TopInv_ite_ctx
import Theorems.hex_91.hex_16.Thm_GlobalTheory_TopInv_prod_det_add
import Theorems.hex_3b.hex_1f.Thm_GlobalTheory_TopInv_redP_add_q
import Theorems.hex_67.hex_07.Thm_GlobalTheory_TopInv_unitV_det_add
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
variable {E K : Type} [Field E] [NumberField E] [Field K]
variable {P : HeightOneSpectrum (𝓞 E)}
variable {q : ℕ}
variable [StarRing E]
theorem solution (hq : (q : 𝓞 E) ∈ P.asIdeal) (hq0 : (q : E) ≠ 0) (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K)
    (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (k₀ rS r t j c' n' n : ℕ) (hc : c' = 0) (x z : HomE E (n' + c') (n + 0))
    (hz : ∀ s l, IntAt P (z (Pi.single s 1) l / q)) :
    PhiGS q ψ₀ χ k₀ rS r t j c' n' 0 n (x + z) = PhiGS q ψ₀ χ k₀ rS r t j c' n' 0 n x := by
  subst hc
  have hZ := entB_int k₀ (fun i => i + 1) (fun i => i + 1) z hz
  have h0 := fun p p' => entB_row (q := q) k₀ (fun i => i + 1) (fun i => i + 1) x (p := p) p'
  unfold PhiGS lamGvS
  dsimp only
  rw [entB_add]
  generalize entB q k₀ 0 n' 0 n (fun i => i + 1) (fun i => i + 1) x = M at *
  generalize entB q k₀ 0 n' 0 n (fun i => i + 1) (fun i => i + 1) z = Z at *
  have a1 := fun a p p' => intAt_add_iff (a := a) (hZ p p')
  have a2 := fun a p p' => intAt_add_iff (a := a) (intAt_of_div hq0 (hZ p p'))
  have a3 := fun a p p' => redP_add_q hq hq0 a (hZ p p')
  refine ite_ctx (by simp only [add_div, a1, a2, a3]) fun h => ?_
  beta_reduce
  · have hM : ∀ p p', p' < r + (j - 1) * t → IntAt P (M p p') := fun p p' hp' => by
      by_cases hp : p < n + 0
      · exact h.1 p p' hp hp'
      · rw [h0 p p' hp]; exact zero_mem (intS P)
    rw [prod_det_add hq hq0 χ r t (j - 1) M Z hZ hM,
      unitV_det_add hq hq0 _ M Z hZ (fun s : Fin (r + (j - 1) * t) => s.1) fun s s' => hM _ _ s'.2,
      Finset.sum_add_distrib, Finset.sum_add_distrib, add_add_add_comm, redP_add_q hq hq0]
    rw [add_div]
    exact (intAt_sum_div _ _ fun i => hZ _ _).add (intAt_sum_div _ _ fun i => hZ _ _)
