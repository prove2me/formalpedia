-- Prove2me | Theorems.hex_1c.hex_1f.Thm_GlobalTheory_BotSmallDict_CosetCong_cosetFn_ne_zero
-- name    : GlobalTheory.BotSmallDict.CosetCong.cosetFn_ne_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T22:13:05.336108+00:00
-- url     : https://prove2.me/theorems/1c1f50fe-8112-577c-bb81-6ee3528787b7
-- title:
--   Coset Cong: coset Fn ne zero
-- statement:
--   The Coset Cong construction uses the coset Fn ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitBlockCosetIffMaximalLevelCongruentConjIdeal.lean#L196-L207
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitBlockCosetIffMaximalLevelCongruentConjIdeal.lean#L196-L207

import Mathlib
import Definitions.hex_b5.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodIdemEmpty
import Definitions.hex_94.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardLatticeDoubleCosetClassesStabilisers
import Definitions.hex_7a.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsThetaFunctionStandardPairSecond
import Definitions.hex_0e.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentSumInfPartIntegralOneSubMem
import Definitions.hex_dd.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitBlockCosetIffMaximalLevelCongruentConjIdeal
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.Theta IsDedekindDomain NumberField Finset MeasureTheory
open Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 Formalism.L2.Indef.Tree.ArchimedeanLeafBounds.Cuts
open Formalism.DivisionValues (vw)
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.FunObj.SqNum GlobalTheory.RowTest
open GlobalTheory.IndefiniteRowSideFullHecke.UnitCharTriangle (Tri)
open GlobalTheory.NormSum (Pair Tup)
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.BotSmallDict GlobalTheory.NormExact
open scoped Pointwise
noncomputable section
open GlobalTheory GlobalTheory.BotSmallDict GlobalTheory.BotSmallDict.CosetCong
open GlobalTheory.BotClassDict GlobalTheory.BotFormula
variable {D : D7}

theorem GlobalTheory.BotSmallDict.CosetCong.cosetFn_ne_zero {S T : HSp D} (a : Formalism.L2.Theta.AE D) (I : Ideal (𝓞 D.host.E)) (o : ℕ) (y : WO S T) :
    cosetFn a I (unitPt S T a o) y ≠ 0 ↔ IsHalf a y ∧
      ∀ i j, (y.map (finQ D)) i j - (if i.1 = o + j.1 then finQ D a else 0) ∈ hatId D I := by sorry
