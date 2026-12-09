-- Prove2me | Theorems.hex_24.hex_53.Thm_GlobalTheory_CompanionTheory_PairDom_isMulRightInvariant_GA
-- name    : GlobalTheory.CompanionTheory.PairDom.isMulRightInvariant_GA
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T00:05:50.456483+00:00
-- url     : https://prove2.me/theorems/245332aa-a18e-5949-85bf-4541c76e0f79
-- title:
--   Pair Dom: is Mul Right Invariant GA
-- statement:
--   The Pair Dom construction uses the is Mul Right Invariant GA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsFundamentalDomainRangeProdMap.lean#L65-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsFundamentalDomainRangeProdMap.lean#L65-L75

import Mathlib
import Definitions.hex_c8.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ProperRatH
import Definitions.hex_f1.hex_97.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightHaarMeasure
import Definitions.hex_44.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsFundamentalDomainRangeProdMap
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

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

theorem GlobalTheory.CompanionTheory.PairDom.isMulRightInvariant_GA (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ)
    [m : MeasurableSpace (GA E a)] [hm : BorelSpace (GA E a)] (μ : Measure (GA E a)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by sorry
