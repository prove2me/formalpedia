-- Prove2me | Theorems.hex_26.hex_65.Thm_P2M_GlobalTheory_TwistDecomp_adj_eq__9c425ecbe84d
-- name    : P2M_GlobalTheory_TwistDecomp_adj_eq__9c425ecbe84d
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T19:12:03.014186+00:00
-- url     : https://prove2.me/theorems/2665280c-0c42-5723-a60d-56140593e3ca
-- title:
--   P2 M Global Theory Twist Decomp adj eq  9c425ecbe84d: P2 M Global Theory Twist Decomp adj eq  9c425ecbe84d
-- statement:
--   The P2 M Global Theory Twist Decomp adj eq  9c425ecbe84d construction uses the P2 M Global Theory Twist Decomp adj eq  9c425ecbe84d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHomSpaceDualIsotropicMiddleDecomposition.lean#L18-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsHomSpaceDualIsotropicMiddleDecomposition.lean#L18-L18

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_d4.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_CovolOneIntegralAdd
import Definitions.hex_fc.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHomSpaceDualIsotropicMiddleDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwistDecomp
local infixl:70 " ⬝ " => HMul.hMul
variable {D : D7}

theorem P2M_GlobalTheory_TwistDecomp_adj_eq__9c425ecbe84d {m n : ℕ} (A : Matrix (Fin m) (Fin n) D.host.E) : adj D A = Aᴴ := by sorry

alias «GlobalTheory».«TwistDecomp».«adj_eq'» := P2M_GlobalTheory_TwistDecomp_adj_eq__9c425ecbe84d
