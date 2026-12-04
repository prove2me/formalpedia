-- Prove2me | Theorems.hex_24.hex_8f.Thm_GlobalTheory_ObjExCompare_compare
-- name    : GlobalTheory.ObjExCompare.compare
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:05:57.688885+00:00
-- url     : https://prove2.me/theorems/248f3ba1-6396-5060-9bc5-9471e913c996
-- title:
--   Obj Ex Compare: compare
-- statement:
--   The Obj Ex Compare construction uses the compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ObjOnNarrowOfObjectsExist.lean#L1026-L1035
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ObjOnNarrowOfObjectsExist.lean#L1026-L1035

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
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and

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

theorem GlobalTheory.ObjExCompare.compare (Q : PtProp) :
    (ObjEx Q ↔ Scheme first Q) ∧ (ObjectsExist Q ↔ Scheme second Q) ∧
    (∀ w w' : Switch, w.Covers w' → Scheme w Q → Scheme w' Q) ∧
    (∀ w : Switch, Scheme { w with canonOff := true } Q ↔ Scheme { w with canonOff := false } (Q.and OffCanon)) ∧
    (ObjEx Q ↔ ObjOn NarrowHost Q ∧ ObjOn OtherHost Q) ∧ (ObjOn NarrowHost Q ↔ Scheme firstNarrow Q) ∧
    (ObjectsExist (Q.and OffCanon) → ObjOn NarrowHost Q) ∧
    (ObjectsExist (Q.and OffCanon) → (ObjEx Q ↔ ObjOn OtherHost Q)) := by sorry
