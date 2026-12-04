-- Prove2me | Theorems.hex_2b.hex_fb.Thm_GlobalTheory_LowerIntegralMul_main
-- name    : GlobalTheory.LowerIntegralMul.main
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:25:54.403098+00:00
-- url     : https://prove2.me/theorems/2bfbbde7-d42b-5d30-8fcd-c16d20e1ea93
-- title:
--   Lower Integral Mul: main
-- statement:
--   The Lower Integral Mul construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntLowMul.lean#L30-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/IntLowMul.lean#L30-L35

import Definitions.hex_09.hex_5e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZsVolCut
import Definitions.hex_34.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntLowMul
import Theorems.hex_3b.hex_42.Thm_Formalism_FourierDecayAlt_P_A6x7_Hess_main
import Theorems.hex_1c.hex_2f.Thm_Formalism_FourierDecayAlt_P_A6x7_Ind_main
import Theorems.hex_08.hex_11.Thm_Formalism_FourierDecayAlt_P_A6x7_Osc_main
import Theorems.hex_0c.hex_46.Thm_Formalism_FourierDecayAlt_P_A6x7_admitted_main
import Theorems.hex_36.hex_1c.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_main
import Theorems.hex_a0.hex_75.Thm_Formalism_MainNotions_LocalOrbitGerms_Dec_main
import Theorems.hex_df.hex_ed.Thm_GlobalTheory_UpperUnipotentMul_main
import Theorems.hex_10.hex_13.Thm_PI_CMT_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LowerIntegralMul

theorem GlobalTheory.LowerIntegralMul.main : ∀ {F E : Type} [inst : Field F] [inst_1 : ValuativeRel F] [inst_2 : TopologicalSpace F] [inst_3 : CommRing E]
    [inst_4 : Algebra F E] [inst_5 : TopologicalSpace E] [inst_6 : MeasurableSpace E] (Mp : Formalism.MainNotions.S.Loc.Model F E)
    {n : ℕ} {l l' : Matrix (Fin n) (Fin n) E},
    Formalism.MainNotions.S.TieN.IntLow Mp l → Formalism.MainNotions.S.TieN.IntLow Mp l' → Formalism.MainNotions.S.TieN.IntLow Mp (l * l') := by sorry
