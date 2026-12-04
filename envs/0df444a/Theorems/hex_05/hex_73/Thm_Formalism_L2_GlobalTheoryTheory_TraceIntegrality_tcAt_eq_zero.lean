-- Prove2me | Theorems.hex_05.hex_73.Thm_Formalism_L2_GlobalTheoryTheory_TraceIntegrality_tcAt_eq_zero
-- name    : Formalism.L2.GlobalTheoryTheory.TraceIntegrality.tcAt_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:01:05.917594+00:00
-- url     : https://prove2.me/theorems/05731f8e-0641-5038-931d-209ad2ef9c70
-- title:
--   Trace Integrality: tc At eq zero
-- statement:
--   The Trace Integrality construction uses the tc At eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ThirdPropositionOfClass.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/GL4/ThirdPropositionOfClass.lean#L93-L95

import Definitions.hex_06.hex_1c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_LowerSlopeInequalityFamily
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_50.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_ThirdPropositionOfClass
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.TraceIntegrality
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.HN Formalism.MainNotions.flipTwoThree Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps
variable {D : D7} {u : D.what₂.Word} (CV : ColVal D u)

theorem Formalism.L2.GlobalTheoryTheory.TraceIntegrality.tcAt_eq_zero {v : InfinitePlace D.what₂.LL} {c : (D.mem u).C.cls 0} {x : ((D.fm u).lat 0).V} (h : CV.co x c = 0) :
    tcAt CV v c x = 0 := by sorry
