-- Prove2me | Theorems.hex_14.hex_49.Thm_GlobalTheory_SlopeRec_exists_deepLevel
-- name    : GlobalTheory.SlopeRec.exists_deepLevel
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T10:13:22.613524+00:00
-- url     : https://prove2.me/theorems/1449b25e-4b41-540b-898c-1c5ecf95a06a
-- title:
--   Slope Rec: exists deep Level
-- statement:
--   The Slope Rec construction uses the exists deep Level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsCharsPrime.lean#L57-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/ExistsCharsPrime.lean#L57-L66

import Mathlib
import Definitions.hex_da.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FacWithCsNonneg
import Definitions.hex_f3.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MemLevEigenIffTransl
import Definitions.hex_70.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormNegCmConstantEqAtAllEmbeddings
import Definitions.hex_8e.hex_2a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_HalfLatticeTypes
import Definitions.hex_9d.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsCoeffTypeNormsPrincipal
import Definitions.hex_9d.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsCharsPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SlopeRec
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta GlobalTheory.IndefiniteRowSideFullHecke.DescentConstants
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open Formalism.L2.Pj hiding kap
open GlobalTheory.LevDesc GlobalTheory.IndefiniteRowSideFullHecke.LevelCuspCharacters
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem GlobalTheory.SlopeRec.exists_deepLevel (L : SizeData₂ D) {Q : Par D} (hQ : Q.Pins) (h5 : 5 ≤ D.host.splitBound)
    (h15 : Nat.Coprime 15 (D.host.g 0 * D.host.g 1)) :
    ∃ l : Level Q.H, (l.M = levDeep D L ∧ l.A = 1 ∧ Q.l.Dvd l) ∧ IsTypeLevel l := by sorry
