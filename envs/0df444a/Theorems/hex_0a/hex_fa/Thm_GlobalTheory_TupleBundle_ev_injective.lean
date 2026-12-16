-- Prove2me | Theorems.hex_0a.hex_fa.Thm_GlobalTheory_TupleBundle_ev_injective
-- name    : GlobalTheory.TupleBundle.ev_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T18:07:12.410355+00:00
-- url     : https://prove2.me/theorems/0afae560-4956-534f-b79d-1aace0dcf274
-- title:
--   Tuple Bundle: ev injective
-- statement:
--   The Tuple Bundle construction uses the ev injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResGInjectiveOfTop.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ResGInjectiveOfTop.lean#L38-L39

import Mathlib
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_e3.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsLBGenTrivOfRatios
import Definitions.hex_d9.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GenericTrivialisationSectionAndPullback
import Definitions.hex_56.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResGInjectiveOfTop
import Theorems.hex_b0.hex_91.Thm_GlobalTheory_CubeLift_ev_injective
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_b8.hex_df.Thm_GlobalTheory_PsiAbelian_ev_injective
import Theorems.hex_c6.hex_cc.Thm_GlobalTheory_TorsionMatrix_ev_injective

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.KeyCl GlobalTheory.Ex GlobalTheory.KeyEven
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open Classical
noncomputable section
open GlobalTheory GlobalTheory.TupleBundle
variable {Ω : Type} [Field Ω]

theorem GlobalTheory.TupleBundle.ev_injective (V : (Sp Ω).Opens) (hV : ⊤ ≤ V) : Function.Injective (ev V hV) := by sorry
