-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.MAx3.AB.QA_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:38:42.344585+00:00
-- url     : https://prove2.me/submissions/0bc93a82-dd29-4c29-8807-95fee073161c

import Mathlib
import Definitions.hex_57.hex_1a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RhoAntitoneOfInterlacing
import Definitions.hex_8b.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_QuasiDeterminantFromEntries
import Definitions.hex_a9.hex_09.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ResidueForm
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_b1.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdmissibleRecOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_4d.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EnergyEstimateFromParts
import Definitions.hex_2b.hex_68.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivedCoefficientIntegrable
import Definitions.hex_ed.hex_c4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SquareIntegrableGammaZetabarInv
import Definitions.hex_49.hex_c9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterlaceSignTwo
import Definitions.hex_e0.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ModelWordsAssemble
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_2e.hex_49.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleInv
import Definitions.hex_66.hex_df.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleSS
import Definitions.hex_67.hex_af.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PositionInsertionDiagonalCompat
import Definitions.hex_8d.hex_f0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ScalarCommuteTransposedRMatrixEntry
import Definitions.hex_74.hex_c2.Def_Formalism_HermitianCurvature_StatementFr
import Definitions.hex_89.hex_10.Def_Formalism_HermitianCurvature_StatementMA
import Definitions.hex_c8.hex_7c.Def_Formalism_HermitianCurvature_StatementR
import Definitions.hex_1c.hex_6e.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PolyInMul
import Definitions.hex_6c.hex_ca.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IsAdmissibleSplittingCharPairMulTwist
import Theorems.hex_8e.hex_53.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_QA_zero
import Theorems.hex_fc.hex_69.Thm_Formalism_FourierDecayAlt_P_MAx3_Z_QA_add
import Theorems.hex_cd.hex_be.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_quadratic_form_lowering
import Theorems.hex_69.hex_2d.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_quadratic_form_raising
import Theorems.hex_03.hex_4f.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_quadratic_form_lowering_base
import Theorems.hex_cd.hex_52.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_QA_finsum
import Theorems.hex_5b.hex_52.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_io_apply
import Theorems.hex_25.hex_f5.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_xv_NFD
import Theorems.hex_23.hex_78.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_ee_BA
import Theorems.hex_2b.hex_5b.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_yv_NFD
import Theorems.hex_04.hex_a7.Thm_Formalism_FourierDecayAlt_P_MAx3_AB_gb_apply
import Theorems.hex_ed.hex_6b.Thm_Formalism_FourierDecayAlt_P_Wd7_io_apply


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.MAx3 Formalism.FourierDecayAlt.P.MAx3.AB
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.MA Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr MeasureTheory
open Formalism.FourierDecayAlt.P.MAx3.Z Formalism.FourierDecayAlt.P.MAx3.AD
open ComplexConjugate
noncomputable section
variable {P : M.Par} {l : ℕ} {L : LevelData (A P (DQ P)) P.r} {w : List ℝ} {Y : ℝ} {j : M.Ty P → SmQ P.r P.TT}
variable (hTTp : 0 < P.TT) (hL : IsModelLevel P (DQ P) L) (hLaw : (DQ P).Laws P.TT)
  (hS : SitesOK (K := ℂ) (startM P (DQ P) l).QQ (sites P (DQ P)))
  (hFr : ∀ w : List ℝ, M.CutWord P l (wordP w) → IsFrame L (ofWord L (startM P (DQ P) l) (wordP w)))
  (hcw : M.CutWord P l (wordP w))
include hTTp hL hLaw hS hFr hcw
namespace Formalism.FourierDecayAlt.P.MAx3.AB
theorem _root_.solution {m0 : ℕ} (hD : JDecay P L j m0) (hA : JAdj P L j m0) (hm0 : w.length + (w.length + 2) ≤ m0)
    {ψ : ℝ → ℝ} (hψ : admitted ψ) (e : Ix (Fin w.length)) : QA L j (vv P l L w ψ e) (zv P l L w Y e) := by
  have hx := xv_NFD hTTp hL hLaw hS hFr hcw e
  unfold zv
  refine QA_add (QA_finsum _ _ fun e' _ => ?_) (QA_finsum _ _ fun e' _ => ?_)
  · rw [Matrix.star_apply]
    unfold g1
    rw [io_apply]
    by_cases h : e' = e
    · rw [if_pos h]
      exact quadratic_form_lowering hTTp hL hLaw hD hA hm0 hψ hx Y _ (yv_NFD hTTp hL hLaw hS hFr hcw false e')
    · rw [if_neg h, star_zero, zero_mul]; exact QA_zero _
  · rw [Matrix.star_apply]
    have e2 : g2 P l L w Y e' e = gb P l L w Y true e' e := rfl
    rw [e2, gb_apply hTTp hL hLaw hS hFr hcw, if_pos rfl, star_add, add_mul]
    refine QA_add ?_ (quadratic_form_lowering_base hTTp hL hLaw hD hA hm0 hψ hx Y _ (ee_BA hTTp hL hLaw hS hFr hcw e' e)
      (yv_NFD hTTp hL hLaw hS hFr hcw true e'))
    by_cases h : e' = e
    · rw [if_pos h]
      exact quadratic_form_raising hTTp hL hLaw hD hA hm0 hψ hx Y _ (yv_NFD hTTp hL hLaw hS hFr hcw true e')
    · rw [if_neg h, star_zero, zero_mul]; exact QA_zero _
end Formalism.FourierDecayAlt.P.MAx3.AB
