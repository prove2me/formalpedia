-- Prove2me | Theorems.hex_10.hex_2d.Thm_P2M_Formalism_L2_SG_Pf_Coef_rhoA_gl_inv__40ad60082c7a
-- name    : P2M_Formalism_L2_SG_Pf_Coef_rhoA_gl_inv__40ad60082c7a
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:04.38054+00:00
-- url     : https://prove2.me/theorems/102da73e-b842-5201-a198-1f15ffc2dbe9
-- title:
--   P2 M Formalism L2 SG Pf Coef rho A gl inv  40ad60082c7a: P2 M Formalism L2 SG Pf Coef rho A gl inv  40ad60082c7a
-- statement:
--   The P2 M Formalism L2 SG Pf Coef rho A gl inv  40ad60082c7a construction uses the P2 M Formalism L2 SG Pf Coef rho A gl inv  40ad60082c7a property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CountCos.lean#L241-L245
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CountCos.lean#L241-L245

import Definitions.hex_64.hex_c1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LocOrbCut
import Definitions.hex_d0.hex_4a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalOrbitGerms
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CountCos
import Theorems.hex_7b.hex_62.Thm_Formalism_MainNotions_S_LevR_Ctx_IsEePM_sum

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef
open Formalism.MainNotions.S Formalism.L2.SG.Pf.LocOrbSumPf Formalism.MainNotions.LocalOrbitGerms
open Classical
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable (M : Loc.Model F E) {m : ℕ} (a : Loc.Pt E (m + 1))

theorem P2M_Formalism_L2_SG_Pf_Coef_rhoA_gl_inv__40ad60082c7a (g : GL (Fin (Formalism.MainNotions.LocalModelPeriodLattices.tr a).1.sum) E) :
    rhoA a (((g⁻¹ : GL (Fin (Formalism.MainNotions.LocalModelPeriodLattices.tr a).1.sum) E)) :
        Matrix (Fin (Formalism.MainNotions.LocalModelPeriodLattices.tr a).1.sum) (Fin (Formalism.MainNotions.LocalModelPeriodLattices.tr a).1.sum) E) *
      rhoA a (g : Matrix (Fin (Formalism.MainNotions.LocalModelPeriodLattices.tr a).1.sum) (Fin (Formalism.MainNotions.LocalModelPeriodLattices.tr a).1.sum) E) = 1 := by sorry

alias «Formalism».«L2».«SG».«Pf».«Coef».«rhoA_gl_inv'» := P2M_Formalism_L2_SG_Pf_Coef_rhoA_gl_inv__40ad60082c7a
