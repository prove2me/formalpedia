-- Prove2me | Theorems.hex_02.hex_fb.Thm_P2M_Formalism_L2_KerInert_JetsModel_wModel___ab53d22dbda3
-- name    : P2M_Formalism_L2_KerInert_JetsModel_wModel___ab53d22dbda3
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T04:03:34.908346+00:00
-- url     : https://prove2.me/theorems/02fb1f2e-7e6c-5534-a7e6-e68d57c11236
-- title:
--   P2 M Formalism L2 Ker Inert Jets Model w Model   ab53d22dbda3: P2 M Formalism L2 Ker Inert Jets Model w Model   ab53d22dbda3
-- statement:
--   The P2 M Formalism L2 Ker Inert Jets Model w Model   ab53d22dbda3 construction uses the P2 M Formalism L2 Ker Inert Jets Model w Model   ab53d22dbda3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/JetsModel.lean#L24-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/JetsModel.lean#L24-L46

import Definitions.hex_b7.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_TestVectorMemSchwartzBruhat
import Definitions.hex_5a.hex_3e.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_GenusOneDatumExistence
import Definitions.hex_b4.hex_e8.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_SigmaAlg
import Definitions.hex_a0.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_ConjCls
import Definitions.hex_cc.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_JetsModel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open Formalism.L2.KerInert.JetsModel
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric

theorem P2M_Formalism_L2_KerInert_JetsModel_wModel___ab53d22dbda3 (D : D7) (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (hcc : IsCurveIdeal D cc) (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ)
    {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p]) : (wModel lam (lamOf D cc δ)).Δ = 1 := by sorry

alias «Formalism».«L2».«KerInert».«JetsModel».«wModel_Δ» := P2M_Formalism_L2_KerInert_JetsModel_wModel___ab53d22dbda3
