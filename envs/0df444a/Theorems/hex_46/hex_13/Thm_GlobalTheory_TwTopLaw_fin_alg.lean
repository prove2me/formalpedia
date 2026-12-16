-- Prove2me | Theorems.hex_46.hex_13.Thm_GlobalTheory_TwTopLaw_fin_alg
-- name    : GlobalTheory.TwTopLaw.fin_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:08:24.104514+00:00
-- url     : https://prove2.me/theorems/461304c4-76ca-5814-b31f-f7758885a935
-- title:
--   Tw Top Law: fin alg
-- statement:
--   The Tw Top Law construction uses the fin alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TopLevelDatumTransformAtTwistPrimeUnderLevels.lean#L43-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TopLevelDatumTransformAtTwistPrimeUnderLevels.lean#L43-L50

import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_1a.hex_08.Def_Formalism_LocalToGlobal_Columns_ChainTopLawTw
import Definitions.hex_e5.hex_79.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TopLevelDatumTransformAtTwistPrimeUnderLevels
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions Formalism.L2.Ker GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwTop
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TwTopLaw
open Matrix
variable {k K : Type} [CommRing k] [Field K]

theorem GlobalTheory.TwTopLaw.fin_alg {K : Type} [Field K] (a bb x y s1 s2 XA XB c d : K) (hS : s1 * s2 * (XA * XB) = x⁻¹ * y) (k1 : x * a = 1)
    (k2 : y * bb = 1) : a⁻¹ * (XA * XB * c * d) * s1 * s2 = bb⁻¹ * (c * d) := by sorry
