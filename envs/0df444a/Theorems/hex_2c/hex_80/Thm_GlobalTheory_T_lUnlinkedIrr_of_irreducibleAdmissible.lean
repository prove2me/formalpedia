-- Prove2me | Theorems.hex_2c.hex_80.Thm_GlobalTheory_T_lUnlinkedIrr_of_irreducibleAdmissible
-- name    : GlobalTheory.T.lUnlinkedIrr_of_irreducibleAdmissible
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T04:04:31.490666+00:00
-- url     : https://prove2.me/theorems/2c8063f7-9671-5b21-8235-1d5d18afe597
-- title:
--   T: l Unlinked Irr of irreducible Admissible
-- statement:
--   The T construction uses the l Unlinked Irr of irreducible Admissible property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnlinkedProductIrreducibleAltBis.lean#L9-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnlinkedProductIrreducibleAltBis.lean#L9-L10

import Mathlib
import Definitions.hex_ef.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LUnlinkedIrr
import Definitions.hex_64.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_SegmentDerivatives_CuspPairSubGeneric
import Definitions.hex_cc.hex_f2.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_LeibnizDerivatives_GenericProdIff
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_8b.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnlinkedProductIrreducibleAltBis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.lUnlinkedIrr_of_irreducibleAdmissible : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k], GlobalTheory.Published.IrreducibleAdmissibleGL → Zc.LSegJacquet k → GlobalTheory.Published.GeometricLemmaFiltration → GlobalTheory.BZSeg.NuPair k → GlobalTheory.BZSeg.WhitRankStd k → GlobalTheory.BZSeg.ProdIrrFiniteLength k → GlobalTheory.BZSeg.LUnlinkedIrr k := by sorry
