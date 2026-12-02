-- Prove2me | solution 1 for UpperTheory.V.Fr.flag
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T18:14:11.952859+00:00
-- url     : https://prove2.me/submissions/e06b3b48-7175-4995-8f41-65b9e044510e

import Definitions.hex_f0.hex_a5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_Integral
import Definitions.hex_3b.hex_0c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_FlagLoc
import Definitions.hex_21.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CharpolyFlag
import Definitions.hex_9b.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_CoB
import Definitions.hex_d5.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_FrobeniusSmoothVectors_ZpowWNe
import Theorems.hex_5a.hex_7e.Thm_GlobalTheory_constDerivEval_X
import Theorems.hex_61.hex_96.Thm_GlobalTheory_mvEvalAdic_C
import Theorems.hex_65.hex_84.Thm_GlobalTheory_mvEvalAdic_X
import Theorems.hex_c3.hex_ff.Thm_GlobalTheory_mvEvalAdic_coe
import Theorems.hex_bc.hex_70.Thm_GlobalTheory_pderivEval_X
import Theorems.hex_fe.hex_52.Thm_P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
import Theorems.hex_e0.hex_15.Thm_P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
import Theorems.hex_9e.hex_bb.Thm_P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
import Theorems.hex_24.hex_6c.Thm_UpperTheory_V_Alg_Lift_map_hom
import Theorems.hex_a8.hex_55.Thm_UpperTheory_V_Fr_chRep_apply
import Theorems.hex_e9.hex_78.Thm_UpperTheory_V_Fr_co_B
import Theorems.hex_6b.hex_5d.Thm_UpperTheory_V_Fr_flag_loc
import Theorems.hex_5e.hex_6e.Thm_UpperTheory_V_Fr_o1
import Theorems.hex_ba.hex_1d.Thm_UpperTheory_V_U3_unitaryThreeReflection_left
import Theorems.hex_07.hex_5c.Thm_UpperTheory_V_U3_unitaryThreeReflection_right
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.constDerivEval_X
attribute [local simp] GlobalTheory.mvEvalAdic_C
attribute [local simp] GlobalTheory.mvEvalAdic_X
attribute [local simp] GlobalTheory.mvEvalAdic_coe
attribute [local simp] GlobalTheory.pderivEval_X
attribute [local simp] P2M_UpperTheory_V_abelian__ev_C_7eb6eca78d51
attribute [local simp] P2M_UpperTheory_V_abelian__ev_X_94e100ce861c
attribute [local simp] P2M_UpperTheory_V_abelian__pt_ofPt_5f314b0a873d
attribute [local simp] UpperTheory.V.Alg.Lift.map_hom
attribute [local simp] UpperTheory.V.Fr.chRep_apply
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_left
attribute [local simp] UpperTheory.V.U3.unitaryThreeReflection_right


section
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
private theorem zpow_w_ne {k : Type} [Field k] {n : ℕ} (hn : n = 2 ∨ n = 3) (a : kˣ) (ha : a ^ 2 ≠ 1)
    (i j : Fin n) (hij : i ≠ j) : a ^ w n i ≠ a ^ w n j := by
  have h1 : a ≠ 1 := by
    rintro rfl
    simp at ha
  have h2 : a ≠ a⁻¹ := by
    intro h
    apply ha
    rw [sq]
    nth_rewrite 2 [h]
    simp
  rcases hn with rfl | rfl
  · fin_cases i <;> fin_cases j <;> simp [w] at hij ⊢
    all_goals first | exact h1 | exact Ne.symm h1 | exact h2 | exact Ne.symm h2
  · fin_cases i <;> fin_cases j <;> simp [w] at hij ⊢
    all_goals first | exact h1 | exact Ne.symm h1 | exact h2 | exact Ne.symm h2
end

set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Alg UpperTheory.V.U3 UpperTheory.V.Fr
namespace UpperTheory.V.Fr
theorem _root_.solution :
    ∀ {l : ℕ} [Fact l.Prime] {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [IsCoef l O] {F : Frame l (ResidueField O)} {C₀ : ℕ} {n : ℕ}, F.Ok C₀ → (n = 2 ∨ n = 3) → ∀ S : Space O F n, ∀ (C : Type) [CommRing C] [IsLocalRing C] (f : S.A →+* C) (v : F.V), UpperTheory.V.W.HasFlag ((S.u.map f).r.comp (F.loc0 v)).toHomUnits ((S.u.map f).ψ v) := by
  intro l _ O _ _ _ _ F C₀ n hF hn S C _ _ f v
  obtain ⟨g, hg⟩ := hF.f3 v
  obtain ⟨hB, hm⟩ := co_B hF hn S
  refine flag_loc _ _ g (fun i j hij => ?_) ?_ (fun s => (S.u.map f).ord v s)
  · have hu : IsUnit (S.ψB v i g - S.ψB v j g) := by
      by_contra hu
      have h1 : S.ψB v i g - S.ψB v j g ∈ S.mB := by
        rw [← hm]
        exact hu
      have h2 : (S.ρ.ψ v i g : S.R) - S.ρ.ψ v j g ∈ maximalIdeal S.R := h1
      have h3 := (res_eq_zero_iff O S.R _).2 h2
      have h4 : ∀ i, res O S.R (S.ρ.ψ v i g) = ((F.Ψ (F.loc v g) ^ w n i : (ResidueField O)ˣ) : ResidueField O) :=
        fun i => S.lift.2.1.2 v i g
      rw [map_sub, h4, h4, sub_eq_zero] at h3
      exact zpow_w_ne hn _ hg i j hij (Units.ext h3)
    have h5 := (hu.map S.inc).map f
    rw [map_sub, map_sub] at h5
    exact h5
  · have h := congrArg (Polynomial.map ((residue C).comp f)) (o1 hF hn S v g)
    rw [← Matrix.charpoly_map, Polynomial.map_prod] at h
    simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C] at h
    exact h
end UpperTheory.V.Fr
