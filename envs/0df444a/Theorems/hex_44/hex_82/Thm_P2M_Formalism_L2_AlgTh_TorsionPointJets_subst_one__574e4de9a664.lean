-- Prove2me | Theorems.hex_44.hex_82.Thm_P2M_Formalism_L2_AlgTh_TorsionPointJets_subst_one__574e4de9a664
-- name    : P2M_Formalism_L2_AlgTh_TorsionPointJets_subst_one__574e4de9a664
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T15:41:53.338273+00:00
-- url     : https://prove2.me/theorems/44828a90-27a0-532a-9773-fe420658a37d
-- title:
--   P2 M Formalism L2 Alg Th Torsion Point Jets subst one  574e4de9a664: P2 M Formalism L2 Alg Th Torsion Point Jets subst one  574e4de9a664
-- statement:
--   The P2 M Formalism L2 Alg Th Torsion Point Jets subst one  574e4de9a664 construction uses the P2 M Formalism L2 Alg Th Torsion Point Jets subst one  574e4de9a664 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/EtJets.lean#L57-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/EtJets.lean#L57-L58

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_ac.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSys
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Definitions.hex_a6.hex_52.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EtJets
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_68.hex_68.Thm_P2M_Formalism_L2_Th1_A_subst_one__7b65fa7ad290

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Formalism Formalism.L2 Formalism.L2.AlgTh
open Formalism.L2.AlgTh.TorsionPointJets
open PowerSeries
open Formalism.L2.Th1.G (JetsIn)
open Formalism.L2.Th1.C (IsLogPair IsOneUnit IntPS jet)
variable {K : Type} [Field K]

theorem P2M_Formalism_L2_AlgTh_TorsionPointJets_subst_one__574e4de9a664 {e : PowerSeries K} (hs : HasSubst e) : subst e (1 : PowerSeries K) = 1 := by sorry

alias «Formalism».«L2».«AlgTh».«TorsionPointJets».«subst_one'» := P2M_Formalism_L2_AlgTh_TorsionPointJets_subst_one__574e4de9a664
