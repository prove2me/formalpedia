-- Prove2me | Theorems.hex_05.hex_54.Thm_Formalism_L2_KerInert_RepFrame_IsLin_repr
-- name    : Formalism.L2.KerInert.RepFrame.IsLin.repr
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T07:10:09.81059+00:00
-- url     : https://prove2.me/theorems/05540c20-2e60-5b1b-a35b-3aababa1ece0
-- title:
--   Is Lin: repr
-- statement:
--   The Is Lin construction uses the repr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L278-L281
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/RepFrame.lean#L278-L281

import Definitions.hex_c1.hex_11.Def_Formalism_LocalToGlobal_InertKernelTheory_FrameLatMap
import Definitions.hex_fc.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_LocalLevelIsKOneAtT
import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
import Definitions.hex_ee.hex_83.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_RepFrame
import Theorems.hex_4e.hex_f0.Thm_Formalism_E_FockPermanent_lin_repr
import Theorems.hex_50.hex_1c.Thm_Formalism_L2_G_Pend_lin_repr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert Formalism.L2.KerInert.RepFrame
open Formalism.MainNotions.FormalGroupSystem Formalism.L2.Th1.D Formalism.L2.Th1.Top Formalism.L2.KerInert.K1
open Formalism.InvariantFactorPaths.G7 (UnrOK)
open Formalism.L2.Th1.CM (MaximalUnramifiedExtension)
open Formalism.L2.G.Pend (Frm zOfX lin_repr)
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
variable {σ : Type} [Fintype σ] {K : Type} [Field K]

theorem Formalism.L2.KerInert.RepFrame.IsLin.repr {L : MvPowerSeries σ K} (h : IsLin L) :
    L = ∑ y, MvPowerSeries.C (MvPowerSeries.coeff (Finsupp.single y 1) L) * MvPowerSeries.X y := by sorry
