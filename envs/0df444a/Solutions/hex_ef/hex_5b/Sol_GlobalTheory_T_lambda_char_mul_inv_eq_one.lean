-- Prove2me | solution 1 for GlobalTheory.T.lambda_char_mul_inv_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:01:49.608042+00:00
-- url     : https://prove2.me/submissions/ab86bdc7-653c-48dd-9b13-88f52c80535d

import Mathlib
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_c8.hex_76.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOneStatement
import Theorems.hex_09.hex_61.Thm_GlobalTheory_RowTypeInv_block_mul
import Theorems.hex_5d.hex_4a.Thm_GlobalTheory_RowTypeInv_entB_eq
import Theorems.hex_26.hex_34.Thm_GlobalTheory_RowTypeInv_intAt_ent
import Theorems.hex_0b.hex_b3.Thm_GlobalTheory_RowTypeInv_red_ent_block
import Theorems.hex_3d.hex_1f.Thm_GlobalTheory_RowTypeInv_red_ent_mul
import Theorems.hex_c8.hex_91.Thm_GlobalTheory_RowTypeInv_red_ent_uni
import Theorems.hex_33.hex_75.Thm_GlobalTheory_RowTypeInv_reduction_det
import Theorems.hex_ec.hex_37.Thm_GlobalTheory_RowTypeInv_superdiag_add
import Theorems.hex_eb.hex_26.Thm_GlobalTheory_RowTypeInv_unitV_mul
import Theorems.hex_d4.hex_68.Thm_P2M_GlobalTheory_RowTypeInv_reduction_sum__0b7260281d76
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
namespace GlobalTheory
open RowTypeInv Formalism.L2.Col.LocE
theorem lamGB_mul_lamGB_inv (E K : Type) [Field E] [NumberField E] [StarRing E] [Field K]
    (P : HeightOneSpectrum (𝓞 E)) (q : ℕ) (hq : q ≠ 0) (hP : (q : 𝓞 E) ∈ P.asIdeal)
    (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (k₀ r t j n : ℕ)
    (hn : r + j * t ≤ n) (g : Sp E (n + 0) ≃ₗ[E] Sp E (n + 0)) (hg : g ∈ LocE.JG P q k₀ r t n 0) :
    LocE.lamGB q ψ₀ χ k₀ r t j n 0 g.toLinearMap * LocE.lamGB q ψ₀ χ k₀ r t j n 0 (g⁻¹).toLinearMap = 1 := by
  have hg' := Subgroup.inv_mem _ hg
  have hr : r ≤ n := by omega
  have e1 : ∀ h ∈ LocE.JG P q k₀ r t n 0,
      redP P (∑ i ∈ Finset.range (r - 1),
        entB q k₀ 0 n 0 n (fun i => i + 1) (fun i => i + 1) h.toLinearMap i (i + 1)) =
      ∑ i ∈ Finset.range (r - 1), redP P (ent h.toLinearMap i (i + 1)) := by
    intro h hh
    rw [← reduction_sum₂ P _ _ fun i => intAt_ent hh i (i + 1)]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    exact entB_eq q k₀ n _ _ _ _ (by omega) (by omega)
  have hb : ∀ i < j, r + i * t + t ≤ n := by
    intro i hi
    have : (i + 1) * t ≤ j * t := Nat.mul_le_mul_right t hi
    rw [add_mul, one_mul] at this
    omega
  have e2 : ∀ h ∈ LocE.JG P q k₀ r t n 0, ∀ i < j,
      redP P (Matrix.det (Matrix.of fun s s' : Fin t =>
        entB q k₀ 0 n 0 n (fun i => i + 1) (fun i => i + 1) h.toLinearMap (r + i * t + s.1) (r + i * t + s'.1))) =
      Matrix.det (Matrix.of fun s s' : Fin t => redP P (ent h.toLinearMap (r + i * t + s.1) (r + i * t + s'.1))) := by
    intro h hh i hi
    have hi' := hb i hi
    have e : (Matrix.of fun s s' : Fin t =>
        entB q k₀ 0 n 0 n (fun i => i + 1) (fun i => i + 1) h.toLinearMap (r + i * t + s.1) (r + i * t + s'.1)) =
        Matrix.of fun s s' : Fin t => ent h.toLinearMap (r + i * t + s.1) (r + i * t + s'.1) := by
      ext s s'
      have := s.2
      have := s'.2
      exact entB_eq q k₀ n _ _ _ _ (by omega) (by omega)
    rw [e]
    exact reduction_det P _ fun s s' => intAt_ent hh _ _
  unfold lamGB lamGv
  rw [mul_mul_mul_comm, ← AddChar.map_add_eq_mul, e1 g hg, e1 _ hg', ← Finset.sum_add_distrib,
    Finset.sum_eq_zero, AddChar.map_zero_eq_one, one_mul, ← Finset.prod_mul_distrib]
  · refine Finset.prod_eq_one fun i hi => unitV_mul _ ?_
    rw [Finset.mem_range] at hi
    rw [e2 g hg i hi, e2 _ hg' i hi, ← Matrix.det_mul,
      block_mul n (r + i * t) t (hb i hi) (fun p p' => redP P (ent g.toLinearMap p p'))
        (fun p p' => redP P (ent (g⁻¹).toLinearMap p p'))
        (fun p p' h h' hp => red_ent_block hq hP hg i p p' h h' hp)
        (fun p p' h h' hp => red_ent_block hq hP hg' (i + 1) p p' (by rw [add_mul, one_mul]; omega)
          (by rw [add_mul, one_mul]; omega) hp)
        (red_ent_mul hg), Matrix.det_one]
  · intro i hi
    rw [Finset.mem_range] at hi
    exact superdiag_add n r hr (fun p p' => redP P (ent g.toLinearMap p p'))
      (fun p p' => redP P (ent (g⁻¹).toLinearMap p p')) (red_ent_uni hq hP hg hr) (red_ent_uni hq hP hg' hr)
      (red_ent_mul hg) i (by omega)
end GlobalTheory
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
set_option maxHeartbeats 1000000
theorem solution : ∀ (E K : Type) [Field E] [NumberField E] [StarRing E] [Field K] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ), q ≠ 0 → (q : 𝓞 E) ∈ P.asIdeal → ∀ (ψ₀ : AddChar (𝓞 E ⧸ P.asIdeal) K) (χ : ℕ → (𝓞 E ⧸ P.asIdeal)ˣ →* Kˣ) (k₀ r t j n : ℕ), r + j * t ≤ n → ∀ g ∈ LocE.JG P q k₀ r t n 0, LocE.lamGB q ψ₀ χ k₀ r t j n 0 g.toLinearMap * LocE.lamGB q ψ₀ χ k₀ r t j n 0 (g⁻¹).toLinearMap = 1 := by
  first | exact @GlobalTheory.lamGB_mul_lamGB_inv | exact GlobalTheory.lamGB_mul_lamGB_inv | (intros; apply GlobalTheory.lamGB_mul_lamGB_inv <;> assumption)
