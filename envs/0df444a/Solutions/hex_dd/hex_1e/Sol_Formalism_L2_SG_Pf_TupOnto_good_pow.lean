-- Prove2me | solution 1 for Formalism.L2.SG.Pf.TupOnto.good_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:18:14.037629+00:00
-- url     : https://prove2.me/submissions/28392163-3bc3-49aa-aebb-f860e3f7b41a

import Mathlib
import Definitions.hex_57.hex_b0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupLift
import Definitions.hex_c9.hex_09.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_TraceIntegralEstimates_LatSpanLeSpan
import Definitions.hex_de.hex_21.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IdentityCellTrace_TraceOneHolds
import Definitions.hex_32.hex_9d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupOnto
import Theorems.hex_d5.hex_36.Thm_Formalism_L2_SG_Pf_TupOnto_good_one
import Theorems.hex_76.hex_74.Thm_Formalism_L2_SG_Pf_TupOnto_good_mul
import Theorems.hex_37.hex_c0.Thm_Formalism_BasicNotions_Loc_GoodCoef_good_one
import Theorems.hex_df.hex_b5.Thm_Formalism_L2_SG_NormCut_good_mul
import Theorems.hex_4d.hex_8d.Thm_Formalism_L2_SG_NormCut_good_one
import Theorems.hex_75.hex_50.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_InLieN_zero
import Theorems.hex_17.hex_7b.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_zero
import Theorems.hex_8d.hex_d0.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_zero
import Theorems.hex_f4.hex_2f.Thm_UpperTheory_MU_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.TupOnto
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef
  PI.TermsAtPtFiniteW.HeisW PI.TermsAtPtFiniteW.LeviW
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
  (aa : Fin n → FractionalIdeal (nonZeroDivisors (𝓞 E)) E)
namespace Formalism.L2.SG.Pf.TupOnto
theorem _root_.solution {M : Matrix (Fin n) (Fin n) E} (hM : Good aa M) (k : ℕ) : Good aa (M ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact good_one aa
  | succ k ih => rw [pow_succ]; exact good_mul aa ih hM
end Formalism.L2.SG.Pf.TupOnto
