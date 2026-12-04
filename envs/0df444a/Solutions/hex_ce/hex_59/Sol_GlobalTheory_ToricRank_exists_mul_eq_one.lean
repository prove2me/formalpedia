-- Prove2me | solution 1 for GlobalTheory.ToricRank.exists_mul_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:37:00.083057+00:00
-- url     : https://prove2.me/submissions/69a3d7a7-542b-4f24-904f-b58d4dd18981

import Mathlib
import Definitions.hex_47.hex_8b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAtSymm
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_fd.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLawPf
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_9f.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsCoprimeTwoSubRtTwoAddRt
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEqSmulOne
import Theorems.hex_1c.hex_e0.Thm_GlobalTheory_ToricRank_exists_mul_eq_smul_one
import Theorems.hex_f1.hex_00.Thm_GlobalTheory_ArcPts_GenPts_LevelPt_ne_zero
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ToricRank
open Matrix
open IsLocalRing
namespace GlobalTheory.ToricRank
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] (e : ℕ) {m n : Type}
    [Fintype m] [DecidableEq m] [Fintype n] (C : Matrix m n R)
    (hC : ∀ u, u ᵥ* C.map (Ideal.Quotient.mk (maximalIdeal R ^ (e + 1))) = 0 → u = 0) :
    ∃ D : Matrix n m R, C * D = 1 := by
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hm := hπ.maximalIdeal_eq
  obtain ⟨c, P, hc, hP⟩ := exists_mul_eq_smul_one (ResidueField R) (C.map (residue R)) fun u hu => by
    choose w hw using fun i => residue_surjective (u i)
    have h₁ : ∀ j, π ∣ (w ᵥ* C) j := fun j => by
      rw [← Ideal.mem_span_singleton, ← hm, ← residue_eq_zero_iff, RingHom.map_vecMul]
      exact (congrArg (fun z => (z ᵥ* C.map (residue R)) j) (funext hw)).trans (congrFun hu j)
    have h₂ := hC (fun i => Ideal.Quotient.mk _ ((π ^ e • w) i)) (funext fun j => by
      refine ((Ideal.Quotient.mk _).map_vecMul C (π ^ e • w) j).symm.trans ?_
      rw [Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton,
        Matrix.smul_vecMul, pow_succ]
      exact mul_dvd_mul_left _ (h₁ j))
    funext i
    have h₃ := Ideal.Quotient.eq_zero_iff_mem.1 (congrFun h₂ i)
    rw [hm, Ideal.span_singleton_pow, Ideal.mem_span_singleton, pow_succ] at h₃
    rw [← hw, Pi.zero_apply, residue_eq_zero_iff, hm, Ideal.mem_span_singleton]
    exact (mul_dvd_mul_iff_left (pow_ne_zero e hπ.ne_zero)).1 h₃
  choose Q hQ using fun i j => residue_surjective (P i j)
  have hu : IsUnit (C * Matrix.of Q).det := by
    rw [← residue_ne_zero_iff_isUnit, RingHom.map_det, RingHom.mapMatrix_apply, Matrix.map_mul,
      show (Matrix.of Q).map (residue R) = P from Matrix.ext hQ, hP, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ hc
  exact ⟨Matrix.of Q * (C * Matrix.of Q)⁻¹, by rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu]⟩
end GlobalTheory.ToricRank
