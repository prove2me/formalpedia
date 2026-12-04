-- Prove2me | Theorems.hex_22.hex_0a.Thm_Formalism_L2_AlgTh_TorsionPointJets_jetsIn_subst_ph
-- name    : Formalism.L2.AlgTh.TorsionPointJets.jetsIn_subst_ph
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T15:41:02.555461+00:00
-- url     : https://prove2.me/theorems/220ae144-9d7b-5fd0-8714-06263ac8d34d
-- title:
--   Torsion Point Jets: jets In subst ph
-- statement:
--   The Torsion Point Jets construction uses the jets In subst ph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/EtJets.lean#L120-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/AlgebraicTheory/AlgebraicTheoryProofs/EtJets.lean#L120-L130

import Definitions.hex_a8.hex_0c.Def_Formalism_LocalToGlobal_AlgebraicTheory_StatementB
import Definitions.hex_23.hex_75.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_AnalyticTransOfAdd
import Definitions.hex_ac.hex_c1.Def_Formalism_LocalToGlobal_TorsionIntegrality_TorsionTranslationPowers_NonsingularJetNorms_AnaSys
import Definitions.hex_fe.hex_4d.Def_Formalism_LocalToGlobal_TorsionIntegrality_RamifiedCurveKernels_FinalA
import Definitions.hex_10.hex_69.Def_Formalism_LocalToGlobal_TorsionIntegrality_SecondCoefficientNorms_PhNormFromDatum
import Definitions.hex_dd.hex_44.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OneLetterGaussSharpTranslateHolds
import Definitions.hex_b8.hex_aa.Def_Formalism_LocalToGlobal_TorsionIntegrality_UniformGaussModels_OrthogonalGaussModels_ThmBGaussOrthOf
import Definitions.hex_a6.hex_52.Def_Formalism_LocalToGlobal_AlgebraicTheory_AlgebraicTheoryProofs_EtJets
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst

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

theorem Formalism.L2.AlgTh.TorsionPointJets.jetsIn_subst_ph {R : Subring K} {l e ph : PowerSeries K} (h : IsLogPair l e)
    (h0 : constantCoeff ph = 0) (hj : ∀ i, 1 ≤ i → jet l ph i ∈ R) :
    JetsIn R ((subst e ph : PowerSeries K) : MvPowerSeries Unit K) := by sorry
