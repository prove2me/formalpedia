-- Prove2me | Theorems.hex_25.hex_15.Thm_Formalism_L2_KerInert_AdmLoc2_admissible_entries_of_kernel_law
-- name    : Formalism.L2.KerInert.AdmLoc2.admissible_entries_of_kernel_law
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T08:06:36.417338+00:00
-- url     : https://prove2.me/theorems/2515c89c-479a-560d-8ffa-62fff4332a16
-- title:
--   Adm Loc2: admissible entries of kernel law
-- statement:
--   The Adm Loc2 construction uses the admissible entries of kernel law property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AdmissibleEntriesOfKernelLaw.lean#L91-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AdmissibleEntriesOfKernelLaw.lean#L91-L101

import Definitions.hex_49.hex_24.Def_Formalism_LocalToGlobal_InertKernelTheory_ThetaSeriesDataHypothesesBelowMaximalLevel
import Definitions.hex_38.hex_e0.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SecondKernelCoupled
import Definitions.hex_27.hex_dd.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_LatticeShapeMiddleHolds
import Definitions.hex_9f.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_FirstKernelSmallOfFrameTwist
import Definitions.hex_e0.hex_9b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AdmissibleEntriesOfKernelLaw
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.AdmLoc2
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.PairingIndexBounds.F
open Formalism.L2.KerInert.AdmLoc (pendG CurveIn XiIn)
open Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelCoupled

theorem Formalism.L2.KerInert.AdmLoc2.admissible_entries_of_kernel_law (hK1 : Formalism.L2.KerInert.KGLt.TranslatesOfInertKernelAtPlace) : AdmAtEnt2 := by sorry
