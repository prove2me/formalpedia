-- Prove2me | Theorems.hex_1d.hex_02.Thm_GlobalTheory_SepPer_le_absNorm_of_natPrime_mem
-- name    : GlobalTheory.SepPer.le_absNorm_of_natPrime_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:07:26.209871+00:00
-- url     : https://prove2.me/theorems/1d02ea98-cf6d-517f-b7a2-a52cc84e77e2
-- title:
--   Sep Per: le abs Norm of nat Prime mem
-- statement:
--   The Sep Per construction uses the le abs Norm of nat Prime mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDepthPaysEveryLoss.lean#L16-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/GridDepthPaysEveryLoss.lean#L16-L30

import Mathlib
import Definitions.hex_f6.hex_16.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_DepthPays
import Definitions.hex_29.hex_b9.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_SevenLogLeLOfPowerBound
import Definitions.hex_5b.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GridDepthPaysEveryLoss
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.Grow
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus Cols SizeRows)
open GlobalTheory.ChainFr GlobalTheory.SepRows GlobalTheory.SepPer Matrix
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SepPer

theorem GlobalTheory.SepPer.le_absNorm_of_natPrime_mem {S : Type*} [CommRing S] [IsDedekindDomain S] [Module.Free ℤ S] [Module.Finite ℤ S]
    {P : Ideal S} (hP : P ≠ ⊤) {p : ℕ} (hp : p.Prime) (h : (p : S) ∈ P) : p ≤ Ideal.absNorm P := by sorry
