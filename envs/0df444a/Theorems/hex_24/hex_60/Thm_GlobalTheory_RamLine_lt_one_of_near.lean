-- Prove2me | Theorems.hex_24.hex_60.Thm_GlobalTheory_RamLine_lt_one_of_near
-- name    : GlobalTheory.RamLine.lt_one_of_near
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T20:59:05.605045+00:00
-- url     : https://prove2.me/theorems/246062ea-b83e-5796-9b20-039f73695013
-- title:
--   Ram Line: lt one of near
-- statement:
--   The Ram Line construction uses the lt one of near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsTameRamified.lean#L206-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsTameRamified.lean#L206-L216

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Definitions.hex_a3.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsOpenCongruenceIdelesAndRealFiniteParts
import Definitions.hex_9b.hex_be.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsTameRamified
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer GlobalTheory.MixModel GlobalTheory.Unf GlobalTheory.LatPair ValuativeRel NumberField Filter
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RamLine
variable {D : D7}
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (p : SplitPt D k)
variable {p} {N : ℕ}

theorem GlobalTheory.RamLine.lt_one_of_near (hN2 : 2 < N) (hN : valuation k (N : k) = 1) {y : AE D} (h1 : cA D y * y = 1)
    (h2 : (p.e + cA D p.e) * (y - 1) = y - 1) (h3 : valuation k (p.pr y) = 1) {a : D.host.E}
    (ha : star a * a = 1) (h : Near p N (y * incA D a)) : valuation k (p.pr y - 1) < 1 := by sorry
