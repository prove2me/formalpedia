-- Prove2me | Theorems.hex_33.hex_d7.Thm_GlobalTheory_CompanionTheory_SegIncDual_dualCl_term
-- name    : GlobalTheory.CompanionTheory.SegIncDual.dualCl_term
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:08:05.877971+00:00
-- url     : https://prove2.me/theorems/33d70062-1e2f-515e-b039-5785fb852a1e
-- title:
--   Seg Inc Dual: dual Cl term
-- statement:
--   The Seg Inc Dual construction uses the dual Cl term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContragredientSegmentProductEquiv.lean#L31-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContragredientSegmentProductEquiv.lean#L31-L44

import Mathlib
import Definitions.hex_5e.hex_58.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_ZelevinskyJacquet_FineJacquetModules_SegDefs
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_bf.hex_78.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SegmentRepresentation
import Definitions.hex_7d.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientProductIrreducible
import Definitions.hex_a8.hex_5b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassCuspidal
import Definitions.hex_2e.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNeg
import Definitions.hex_84.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SegmentDualPrecedesIff
import Definitions.hex_91.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContragredientSegmentProductEquiv
import Theorems.hex_52.hex_d8.Thm_Formalism_MainNotions_LocalSituation_TBeAt_len

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.JHMult Zc Zc.Seg
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SegIncDual
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.SegIncDual.dualCl_term (hA : GlobalTheory.Published.IrreducibleAdmissibleGL) (Δ : Segment k) (hl : Δ.len = (segDual Δ).len)
    (a : Fin Δ.len) : dualCl (Δ.term a) = dec (segDual Δ) (Fin.cast hl a) := by sorry
