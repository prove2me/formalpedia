-- Prove2me | solution 1 for GlobalTheory.MirrorToda.aav_cell
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:44:03.632488+00:00
-- url     : https://prove2.me/submissions/2db8bd6b-2c37-4bf9-b468-4d8469dbd66b

import Mathlib
import Definitions.hex_d2.hex_d8.Def_Development_AbelianVarietyTheory_Definitions_Jets_BasicLiftAll
import Definitions.hex_03.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_QuantumMinorSumPolynomialOperator
import Definitions.hex_62.hex_6a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RootVectorActionCutoff
import Definitions.hex_e0.hex_c2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeylCellMulVecBasis
import Definitions.hex_67.hex_74.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGHeadV
import Definitions.hex_37.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BaseIndexConstantInjective
import Definitions.hex_56.hex_44.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableCsmul
import Definitions.hex_68.hex_6f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RdVOfEq
import Definitions.hex_db.hex_f4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutHLFrozen
import Definitions.hex_79.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QxChain
import Definitions.hex_f0.hex_8a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HomogeneityNaturalDegree
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_b7.hex_95.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftClosedUnderOperations
import Definitions.hex_66.hex_05.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelFormSesquilinearFiniteClass
import Definitions.hex_05.hex_33.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MirrorTodaRadialOperatorPolynomialCoefficientLif
import Theorems.hex_b3.hex_22.Thm_Formalism_FourierDecayAlt_P_PBG_La_AAv
import Theorems.hex_f1.hex_88.Thm_Formalism_FourierDecayAlt_P_PBN_MC_EA_gl
import Theorems.hex_db.hex_b5.Thm_Formalism_FourierDecayAlt_P_PBN_MC_La_apply
import Theorems.hex_da.hex_2d.Thm_Formalism_FourierDecayAlt_P_PBN_MC_map_qminor
import Theorems.hex_2c.hex_b0.Thm_Formalism_FourierDecayAlt_P_SignAntidiagonal_AAv_head
import Theorems.hex_89.hex_f5.Thm_GlobalTheory_MirrorToda_cell_inv_vec
import Theorems.hex_41.hex_a2.Thm_GlobalTheory_MirrorToda_quantumMinor_mirror
import Theorems.hex_21.hex_e3.Thm_GlobalTheory_MirrorToda_wCell_glev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.MirrorToda
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.P.Qx5 Formalism.FourierDecayAlt.P.PBN Formalism.FourierDecayAlt.P.PBN.MC Formalism.FourierDecayAlt.C3
open Formalism.FourierDecayAlt.P.PBG (Emir ep rv)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {D : Set (Mx k r)}
theorem solution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (hD : IsOpen D) {J : Mx k r → E}
    (hS : SmoothLev k r 0 D J) {g : Mx k r} (hg : g ∈ Glev k r (Fin.last r))
    {c : Fin r → ℂ} (hc : c ∈ OmX r) (hW : wCell k r (Fin.last r) c * g ∈ D) (ℓ : ℂ) :
    AAvop k r r le_rfl ℓ J (wCell k r (Fin.last r) c * g) = (∏ a, star (c a)) • (((-1 : ℂ) ^ r) •
      La hD (P.PBG.vK hD J hS) (wCell k r (Fin.last r) c * g) (mq hD ℓ r)) := by
  rw [← P.PBG.La_AAv hD J hS _ ⟨wCell_glev hc hg, hW⟩,
    Formalism.FourierDecayAlt.P.SignAntidiagonal.AAv_head k r _ _ r le_rfl (Matrix.diagonal c) ℓ, map_smul, Matrix.det_diagonal, star_prod,
    ← map_smul (La _ _ _)]
  · congr 1
    unfold mq
    rw [dif_pos le_rfl, quantumMinor_mirror _ (EA_gl hD), La_apply]
    have := map_qminor (SA E hD).val (EA hD) (sR k r r le_rfl) (sR k r r le_rfl) (ℓ + (r : ℂ) - 1)
    simp only [Subalgebra.coe_val] at this
    rw [this]
    rfl
  · intro a p _ hp
    show ((wCell k r (Fin.last r) c * g)⁻¹ *ᵥ bvec (eI k r a)) p = 0
    rw [cell_inv_vec hc hg]
    have : p ≠ esI k r a := fun h => hp ⟨a, h.symm⟩
    simp [bvec, this]
  · intro a b
    show ((wCell k r (Fin.last r) c * g)⁻¹ *ᵥ bvec (eI k r a)) (esI k r b) = _
    rw [cell_inv_vec hc hg]
    by_cases h : a = b
    · subst h; simp [bvec]
    · have : esI k r b ≠ esI k r a := by
        have := a.isLt; have := b.isLt
        have : a.val ≠ b.val := fun e => h (Fin.ext e)
        simp [esI, Fin.ext_iff]; omega
      simp [bvec, this, Matrix.diagonal_apply_ne _ h]
