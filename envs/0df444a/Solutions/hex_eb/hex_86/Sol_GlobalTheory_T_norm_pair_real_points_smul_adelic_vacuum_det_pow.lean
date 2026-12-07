-- Prove2me | solution 1 for GlobalTheory.T.norm_pair_real_points_smul_adelic_vacuum_det_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:55:42.958288+00:00
-- url     : https://prove2.me/submissions/9a9dd643-881d-4d50-ad27-5f1dab08a6f8

import Mathlib
import Definitions.hex_28.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPairRealPointsSmulAdelicVacuumDetPow
import Mathlib
import Definitions.hex_55.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacTheta
import Definitions.hex_62.hex_97.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TotalDegreeSubstFLe
import Definitions.hex_d8.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormPairRealPointsSmulAdelicVacuumDetPowStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_17.hex_a5.Thm_GlobalTheory_NormDict_vacuum_smul_realA
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory
open scoped Classical
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum
open GlobalTheory.NormSum (Pair Tup minorPol ratG intG Cls gam)
open GlobalTheory.NormDict
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ t0 : ℂ} {Q : ℕ} (P : Pair D cc δ t0 Q) (X : Data P), IsDict P X →
    (∀ τ, HasInfExp D X.χB τ (-((P.n τ : ℚ) + (P.d : ℚ) / 2))) →
    ∀ g ∈ GinfC X.A, X.om (g, 1) X.vac = (∏ τ, (compAt X.θ τ (Formalism.L2.Theta.mt X.A g)).det ^ P.n τ) • X.vac := by
  first | exact @GlobalTheory.NormDict.vacuum_smul_realA | exact GlobalTheory.NormDict.vacuum_smul_realA | (intros; apply GlobalTheory.NormDict.vacuum_smul_realA <;> assumption)
end _root_.GlobalTheory.T
