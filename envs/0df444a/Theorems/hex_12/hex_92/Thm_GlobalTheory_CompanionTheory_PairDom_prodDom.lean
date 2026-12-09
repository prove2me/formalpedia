-- Prove2me | Theorems.hex_12.hex_92.Thm_GlobalTheory_CompanionTheory_PairDom_prodDom
-- name    : GlobalTheory.CompanionTheory.PairDom.prodDom
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:25:42.686123+00:00
-- url     : https://prove2.me/theorems/129285ac-77b4-5495-8c97-5371def70de1
-- title:
--   Pair Dom: prod Dom
-- statement:
--   The Pair Dom construction uses the prod Dom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsFundamentalDomainRangeProdMap.lean#L77-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsFundamentalDomainRangeProdMap.lean#L77-L90

import Mathlib
import Definitions.hex_c8.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ProperRatH
import Definitions.hex_f1.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightHaarMeasure
import Definitions.hex_44.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFundamentalDomainRangeProdMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.E1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PairDom

theorem GlobalTheory.CompanionTheory.PairDom.prodDom : RatProper → ProdDom := by sorry
