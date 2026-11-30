-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.Topx1.typ_rho_gap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:48:29.826819+00:00
-- url     : https://prove2.me/submissions/ee4da37c-7850-457d-9995-da3a411060b4

import Definitions.hex_b4.hex_bd.Def_Formalism_HermitianCurvature_StatementTop
import Definitions.hex_28.hex_bc.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RealInputsBuiltClosedForm
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_33.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DifferentialOperatorBracket
import Definitions.hex_66.hex_d3.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HighestWeightPolynomials
import Definitions.hex_33.hex_81.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameCompletion
import Definitions.hex_a8.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ParametersUPrimeForULower
import Theorems.hex_76.hex_77.Thm_Formalism_FourierDecayAlt_P_Topx1_typ_rho_succ
import Theorems.hex_83.hex_fa.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_first_eq_one
import Theorems.hex_41.hex_66.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_last_eq_zero
import Theorems.hex_b4.hex_49.Thm_Formalism_FourierDecayAlt_P_B2x6_base_vector_restriction_zero
import Theorems.hex_91.hex_90.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_first_eq_zero
import Theorems.hex_19.hex_e8.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_last
import Theorems.hex_fa.hex_ca.Thm_Formalism_FourierDecayAlt_P_B2x6_dual_base_vector_restriction_zero
import Theorems.hex_31.hex_23.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_F
import Theorems.hex_b8.hex_32.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_L
import Theorems.hex_45.hex_b8.Thm_Formalism_FourierDecayAlt_P_B2x6_lift_res
import Theorems.hex_78.hex_53.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_zero
import Theorems.hex_5c.hex_2f.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_lie
import Theorems.hex_05.hex_4c.Thm_Formalism_FourierDecayAlt_P_Mx4_gap
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_36.hex_1d.Thm_PI_QnWCellW_cN_val
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_first_eq_one
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_last_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_first_eq_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_last
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.dual_base_vector_restriction_zero
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_F
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_L
attribute [local simp] Formalism.FourierDecayAlt.P.B2x6.lift_res
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] PI.QnWCellW.cN_val


section
section PartBasic
open Finset MeasureTheory NumberField Formalism.FourierDecayAlt
open scoped Matrix
namespace Formalism.FourierDecayAlt.P.Topx1
noncomputable section
section hs
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
end hs
end
end Formalism.FourierDecayAlt.P.Topx1
end PartBasic
noncomputable section PartTypes
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped InnerProductSpace ComplexConjugate
namespace Formalism.FourierDecayAlt.P.Topx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
section adj
variable {k r : ℕ} {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {z : Fin (2 * r + k + 1) → ℂ} {π : Mx k r → (W →L[ℂ] W)}
end adj
section proj
variable {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
end proj
section frames
end frames
section types
private theorem u_add_le_u_of_ok {Q : M.Par} (h : Q.OK) {i : ℕ} (hi1 : 1 ≤ i) :
    ∀ d : ℕ, i + d ≤ Q.k - 1 → Q.u (i + d) ≤ Q.u i := by
  intro d
  induction d with
  | zero => intro _; simp
  | succ d ih =>
    intro hd
    have h2 : max (Q.u (i + d + 1)) (Q.u' (i + d + 1)) + 1 / 2 ≤ min (Q.u (i + d)) (Q.u' (i + d)) - 1 / 2 :=
      h.gap (i + d) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    have a1 := le_max_left (Q.u (i + d + 1)) (Q.u' (i + d + 1))
    have a2 := min_le_left (Q.u (i + d)) (Q.u' (i + d))
    have h3 := ih (by omega)
    show Q.u (i + d + 1) ≤ Q.u i
    linarith
private theorem rho_succ_le_hi_of_ok {Q : M.Par} (h : Q.OK) (π : M.Ty Q) (j : Fin (Q.k - 1)) :
    M.rho Q π ((j : ℕ) + 1) ≤ Q.hi ((j : ℕ) + 1) := by
  rw [typ_rho_succ]
  have hj := j.isLt
  have hg : Q.lo ((j : ℕ) + 1) ≤ Q.hi ((j : ℕ) + 1) := h.gap _ (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
  have h1 := (π j).isLt
  have hw : (Q.wid ((j : ℕ) + 1) : ℝ) ≤ Q.hi ((j : ℕ) + 1) - Q.lo ((j : ℕ) + 1) := by
    first
    | exact Nat.floor_le (by linarith)
    | (unfold M.Par.wid; exact Nat.floor_le (by linarith))
  have h2 : ((π j : Fin _) : ℕ) ≤ Q.wid ((j : ℕ) + 1) := by omega
  have h3 : (((π j : Fin _) : ℕ) : ℝ) ≤ Q.wid ((j : ℕ) + 1) := by exact_mod_cast h2
  linarith
end types
end Formalism.FourierDecayAlt.P.Topx1
namespace Formalism.FourierDecayAlt.P
open Formalism.FourierDecayAlt.P.Topx1
end Formalism.FourierDecayAlt.P
end PartTypes
noncomputable section PartVec
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
namespace Formalism.FourierDecayAlt.P.Topx1
section group
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
end group
section lie
variable {k r : ℕ}
variable {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq]
variable [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end lie
section cap
variable {k r : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp]
  [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp] [FiniteDimensional ℂ Wq]
end cap
section par
open Finset
end par
section final
open Finset
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
end final
end Formalism.FourierDecayAlt.P.Topx1
end PartVec
end

set_option autoImplicit false
noncomputable section
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.Q
open scoped InnerProductSpace ComplexConjugate
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Topx1
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
namespace Formalism.FourierDecayAlt.P.Topx1
theorem _root_.solution (P : M.Par) (hOK : P.OK) (ρ : M.Ty P) (a b : Fin (P.k - 1)) (hab : a < b) :
    ∃ N : ℕ, M.rho P ρ ((a : ℕ) + 1) - M.rho P ρ ((b : ℕ) + 1) = (N : ℝ) + 1 := by
  have ha := a.isLt
  have hb := b.isLt
  have hlt : (a : ℕ) < b := hab
  have r1 := typ_rho_succ P ρ a
  have r3 := typ_rho_succ P ρ b
  have r2 := rho_succ_le_hi_of_ok hOK ρ b
  have hlo : P.lo ((a : ℕ) + 1) = max (P.u ((a : ℕ) + 1 + 1)) (P.u' ((a : ℕ) + 1 + 1)) + 1 / 2 := rfl
  have hloB : P.lo ((b : ℕ) + 1) = max (P.u ((b : ℕ) + 1 + 1)) (P.u' ((b : ℕ) + 1 + 1)) + 1 / 2 := rfl
  have hhi : P.hi ((b : ℕ) + 1) = min (P.u ((b : ℕ) + 1)) (P.u' ((b : ℕ) + 1)) - 1 / 2 := rfl
  have hmono := u_add_le_u_of_ok hOK (i := (a : ℕ) + 1 + 1) (by omega) ((b : ℕ) - a - 1) (by omega)
  have he : (a : ℕ) + 1 + 1 + ((b : ℕ) - a - 1) = (b : ℕ) + 1 := by omega
  rw [he] at hmono
  have hmemA : (a : ℕ) + 1 + 1 ∈ Finset.Icc 1 P.k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hmemB : (b : ℕ) + 1 + 1 ∈ Finset.Icc 1 P.k := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  obtain ⟨x1, hx1⟩ := hOK.int_u _ hmemA
  obtain ⟨x2, hx2⟩ := hOK.int_u' _ hmemA
  obtain ⟨y1, hy1⟩ := hOK.int_u _ hmemB
  obtain ⟨y2, hy2⟩ := hOK.int_u' _ hmemB
  obtain ⟨c1, hc1⟩ : ∃ c : ℤ, max (P.u ((a : ℕ) + 1 + 1)) (P.u' ((a : ℕ) + 1 + 1)) - P.u 1 = c := by
    rcases max_choice (P.u ((a : ℕ) + 1 + 1)) (P.u' ((a : ℕ) + 1 + 1)) with hm | hm
    · exact ⟨x1, by rw [hm]; exact hx1⟩
    · exact ⟨x2, by rw [hm]; exact hx2⟩
  obtain ⟨c2, hc2⟩ : ∃ c : ℤ, max (P.u ((b : ℕ) + 1 + 1)) (P.u' ((b : ℕ) + 1 + 1)) - P.u 1 = c := by
    rcases max_choice (P.u ((b : ℕ) + 1 + 1)) (P.u' ((b : ℕ) + 1 + 1)) with hm | hm
    · exact ⟨y1, by rw [hm]; exact hy1⟩
    · exact ⟨y2, by rw [hm]; exact hy2⟩
  obtain ⟨z, hz⟩ : ∃ z : ℤ, M.rho P ρ ((a : ℕ) + 1) - M.rho P ρ ((b : ℕ) + 1) = z :=
    ⟨c1 - c2 + ((ρ a : ℕ) : ℤ) - ((ρ b : ℕ) : ℤ), by rw [r1, r3, hlo, hloB]; push_cast; linarith⟩
  have m1 := le_max_left (P.u ((a : ℕ) + 1 + 1)) (P.u' ((a : ℕ) + 1 + 1))
  have m2 := min_le_left (P.u ((b : ℕ) + 1)) (P.u' ((b : ℕ) + 1))
  have n0 : (0 : ℝ) ≤ ((ρ a : ℕ) : ℝ) := Nat.cast_nonneg _
  have hge : (1 : ℝ) ≤ M.rho P ρ ((a : ℕ) + 1) - M.rho P ρ ((b : ℕ) + 1) := by linarith
  have hd : (1 : ℝ) ≤ (z : ℝ) := by rw [← hz]; exact hge
  have hd' : (1 : ℤ) ≤ z := by exact_mod_cast hd
  refine ⟨(z - 1).toNat, ?_⟩
  have e1 : ((z - 1).toNat : ℤ) = z - 1 := Int.toNat_of_nonneg (by omega)
  have e2 : (((z - 1).toNat : ℕ) : ℝ) = (z : ℝ) - 1 := by exact_mod_cast e1
  rw [e2, hz]
  ring
end Formalism.FourierDecayAlt.P.Topx1
