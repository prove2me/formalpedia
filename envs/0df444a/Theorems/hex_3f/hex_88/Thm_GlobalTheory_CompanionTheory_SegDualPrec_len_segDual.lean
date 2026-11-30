-- Prove2me | Theorems.hex_3f.hex_88.Thm_GlobalTheory_CompanionTheory_SegDualPrec_len_segDual
-- name    : GlobalTheory.CompanionTheory.SegDualPrec.len_segDual
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T07:02:07.405736+00:00
-- url     : https://prove2.me/theorems/3f88cf99-256c-5556-81ab-8a79a39be7c4
-- title:
--   Seg Dual Prec: len seg Dual
-- statement:
--   The Seg Dual Prec construction uses the len seg Dual property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentDualPrecedesIff.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SegmentDualPrecedesIff.lean#L27-L28

import Mathlib
import Definitions.hex_9f.hex_02.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_LSegJacquet
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_c5.hex_17.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassCuspidalStatement
import Definitions.hex_fe.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassInvolutiveStatement
import Definitions.hex_13.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNegStatement
import Definitions.hex_84.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentDualPrecedesIff
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegDualPrec
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (hc : ∀ x : IrrGL k, x.IsCusp → (dualCl x).IsCusp)
include hc

theorem GlobalTheory.CompanionTheory.SegDualPrec.len_segDual (Δ : Segment k) : (segDual Δ).len = Δ.len := by sorry
