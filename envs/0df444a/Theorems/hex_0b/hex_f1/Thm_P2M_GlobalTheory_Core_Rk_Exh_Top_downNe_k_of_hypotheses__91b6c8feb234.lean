-- Prove2me | Theorems.hex_0b.hex_f1.Thm_P2M_GlobalTheory_Core_Rk_Exh_Top_downNe_k_of_hypotheses__91b6c8feb234
-- name    : P2M_GlobalTheory_Core_Rk_Exh_Top_downNe_k_of_hypotheses__91b6c8feb234
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T06:41:17.506683+00:00
-- url     : https://prove2.me/theorems/0bf1514e-cfec-5a84-981d-7a54bceec754
-- title:
--   P2 M Global Theory Core Rk Exh Top down Ne k of hypotheses  91b6c8feb234: P2 M Global Theory Core Rk Exh Top down Ne k of hypotheses  91b6c8feb234
-- statement:
--   The P2 M Global Theory Core Rk Exh Top down Ne k of hypotheses  91b6c8feb234 construction uses the P2 M Global Theory Core Rk Exh Top down Ne k of hypotheses  91b6c8feb234 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/KplugFill.lean#L18-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/LocalTypeDictionary/KplugFill.lean#L18-L19

import Definitions.hex_53.hex_bf.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_DiscreteSpectrumResidualClassification
import Definitions.hex_8b.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ResidueVanishing_Rethread
import Definitions.hex_3f.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_ThetaIdempotents_ThetaCoefficients_ResCore
import Mathlib
import Definitions.hex_13.hex_b5.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_LocalTypeDictionary_KplugFill
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_80.hex_9d.Thm_Formalism_L2_Host_NGalChrTied_delta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ComplexConjugate Matrix NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.Cusp GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalVolumeLift (FinPl RealMat Lat IsFockVec IsSphOff HidaSetting volQ)
open GlobalTheory.IndefiniteRowSideFullHecke.SphericalZero (ip delta swSec sZero IsKFinVec)
open GlobalTheory.Mem.Th (CptF)
open GlobalTheory.Core.Rk.IP
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Core.Rk.Exh GlobalTheory.RegSW
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.Exh GlobalTheory.Core.Rk.Exh.Top

theorem P2M_GlobalTheory_Core_Rk_Exh_Top_downNe_k_of_hypotheses__91b6c8feb234 : ResidueKilled.DM → GlobalTheory.IndefiniteRowSideFullHecke.SimplePoleTwistedLift.SimplePole → ∀ D : D7, EulerRight D → DownNe D := by sorry

alias «GlobalTheory».«Core».«Rk».«Exh».«Top».«downNe_k_of_hypotheses'» := P2M_GlobalTheory_Core_Rk_Exh_Top_downNe_k_of_hypotheses__91b6c8feb234
