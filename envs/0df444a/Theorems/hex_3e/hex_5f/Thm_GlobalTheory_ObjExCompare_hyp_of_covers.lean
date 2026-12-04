-- Prove2me | Theorems.hex_3e.hex_5f.Thm_GlobalTheory_ObjExCompare_hyp_of_covers
-- name    : GlobalTheory.ObjExCompare.hyp_of_covers
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T20:19:07.407523+00:00
-- url     : https://prove2.me/theorems/3e5fd48e-6351-57af-9b84-d7b5b2d00c82
-- title:
--   Obj Ex Compare: hyp of covers
-- statement:
--   The Obj Ex Compare construction uses the hyp of covers property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ObjOnNarrowOfObjectsExist.lean#L923-L940
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ObjOnNarrowOfObjectsExist.lean#L923-L940

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_FewBadPrimes
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SamePointOfSameScale
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}

theorem GlobalTheory.ObjExCompare.hyp_of_covers {w w' : Switch} (hw : w.Covers w') (eps Cb : ℝ) (he : 0 < eps) :
    ∃ x0 : ℝ, ∀ (C : FC) (C5 c6 : ℝ) (s : Scale) (R : Ranks) (H : Host R) (q0 : ℕ)
      (bs : R.A → R.A → R.A), s.eps = eps → x0 ≤ s.x →
      Hyp w' C C5 c6 Cb s R H q0 bs → Hyp w C (if w'.four then 4 else C5) c6 Cb s R H q0 bs := by sorry
