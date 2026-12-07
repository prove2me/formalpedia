-- Prove2me | Theorems.hex_2b.hex_47.Thm_GlobalTheory_BigTop_Fun_SizeProof_sizeRows_of
-- name    : GlobalTheory.BigTop.Fun.SizeProof.sizeRows_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T13:48:58.399316+00:00
-- url     : https://prove2.me/theorems/2b47d554-570a-5e9c-9847-19819a35fd19
-- title:
--   Size Proof: size Rows of
-- statement:
--   The Size Proof construction uses the size Rows of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizeAtHolds.lean#L166-L312
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizeAtHolds.lean#L166-L312

import Mathlib
import Definitions.hex_a8.hex_8b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_TieTest
import Definitions.hex_3b.hex_4f.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_SizeAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_e7.hex_7d.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RamifiedDiscriminants_FourMulQLeCondN
import Definitions.hex_e4.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeAtHolds
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links
open GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim
open GlobalTheory GlobalTheory.BigTop GlobalTheory.BigTop.Fun GlobalTheory.BigTop.Fun.SizeProof
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {L : SizeData₂ D}
set_option maxHeartbeats 1600000

theorem GlobalTheory.BigTop.Fun.SizeProof.sizeRows_of (P : ParameterChoice' D L) (T : ParamsT D L P) (hC : P.CnW = 10) (hS : SizesAt L)
    (hn : L.sc.x ^ (2 + 8 * L.sc.eps) ≤ (D.R.n : ℝ))
    (hm0 : Real.sqrt (L.sc.x * L.sc.delta1) ≤ (D.R.m : ℝ)) (hm1 : (D.R.m : ℝ) ≤ 2 * Real.sqrt (L.sc.x * L.sc.delta1))
    (hk : L.sc.x ^ (9 / 2 + 10 * L.sc.eps) ≤ (D.R.k : ℝ))
    (hg : ∀ j : Fin 2, ((D.host.g j : ℕ) : ℝ) ≤ Real.exp (9 * L.sc.L)) (hq : ((q0 D : ℕ) : ℝ) < L.sc.X') (hc : D.host.ccK = ⊤)
    (hz : 8 ≤ L.sc.x ^ (L.sc.eps / 4)) (hx : 44 ^ 4 ≤ L.sc.x) : GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup.SizeRows L := by sorry
