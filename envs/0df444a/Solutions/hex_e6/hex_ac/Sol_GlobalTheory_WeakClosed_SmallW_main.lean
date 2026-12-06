-- Prove2me | solution 1 for GlobalTheory.WeakClosed.SmallW.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T23:25:08.796418+00:00
-- url     : https://prove2.me/submissions/18bf97d9-999b-4d9d-ab8e-6533fb360c7f

import Mathlib
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Definitions.hex_12.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ZlTowerGen
import Definitions.hex_6b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WeaklySmallStatement
import Definitions.hex_e0.hex_78.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EpsilonRootSubOneIsPseudoUniformizerTiltStatement
import Definitions.hex_49.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HighPowCoeffMemSpanPowStatement
import Definitions.hex_cc.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerRootPowIdealsTendstoZeroWeakTop
import Theorems.hex_f9.hex_3f.Thm_GlobalTheory_WeakClosed_SmallW_glue
import Theorems.hex_e6.hex_83.Thm_GlobalTheory_T_epsilonRoot_sub_one_isPseudoUniformizer_tilt
import Theorems.hex_f2.hex_d0.Thm_GlobalTheory_T_exists_pow_mul_coeff_mem_span_coeff_zero_pow
import Theorems.hex_4d.hex_bb.Thm_GlobalTheory_T_weakly_small_of_not_isUnit_of_dvd_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices GlobalTheory.WeakClosed
open scoped Topology PowerSeries.WithPiTopology
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.WeakClosed GlobalTheory.WeakClosed.SmallW
namespace GlobalTheory.WeakClosed.SmallW
theorem _root_.solution : ∀ {l : ℕ} [Fact l.Prime] {P : LocPrime l} (AI : LocAinf l P) (s : ℕ), letI := wTop l; ∀ U ∈ 𝓝 (0 : WCb l), ∃ k : ℕ, ∀ z : Ainf l, inclW l ((WittVector.teichmuller l (AI.εroot s) - 1) ^ k * z) ∈ U :=
  glue GlobalTheory.T.epsilonRoot_sub_one_isPseudoUniformizer_tilt GlobalTheory.T.weakly_small_of_not_isUnit_of_dvd_pow GlobalTheory.T.exists_pow_mul_coeff_mem_span_coeff_zero_pow
end GlobalTheory.WeakClosed.SmallW
