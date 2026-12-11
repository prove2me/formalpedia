-- Prove2me | Theorems.hex_3d.hex_e0.Thm_Formalism_MainNotions_ColumnSystems_Pf_std_eq
-- name    : Formalism.MainNotions.ColumnSystems.Pf.std_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T21:45:58.379869+00:00
-- url     : https://prove2.me/theorems/3de0ca8d-7809-510a-81c9-68efe3da1520
-- title:
--   Pf: std eq
-- statement:
--   The Pf construction uses the std eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NdHomSingle.lean#L34-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/NdHomSingle.lean#L34-L86

import Definitions.hex_79.hex_e4.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_StdPolyEq
import Definitions.hex_f6.hex_f5.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_TopOddNeEndAny
import Definitions.hex_92.hex_73.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_MonomialSumEqProdTensor
import Definitions.hex_7d.hex_37.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_NdHomSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G MvPolynomial
variable {C0 CE1 CE2 mu : ℝ} {X : Loc} [NeZero X.m] {β : GlobalTheory X}

theorem Formalism.MainNotions.ColumnSystems.Pf.std_eq (O : Type) [CommRing O] [IsDomain O] (L : LvDat C0 CE1 CE2 mu X β) (a0 : Fin (numSeg X.TT) → ℕ)
    (j0 : Fin (numSeg X.TT))
    (hsg : ∀ j (i : Fin (segS X.TT j)), ¬ (i : ℕ) < (X.seg C0 CE1 CE2 j).sigma → (β j).sg i = 0)
    (hroom : ∀ j, usedX X β a0 j0 (rot _ j) ≤ segAPlus X.TT X.aT j - (β j).oPlus)
    (Std : MonH X) (hStd : (monomial Std (1 : KK O) : RHH O X) = ∏ j, L.stdPoly O j) :
    Std = rig L a0 j0 + ((∑ j, (Finsupp.single ((topStart X j, true), 0) ((X.seg C0 CE1 CE2 j).Qj X.p * a0 j) +
      zPart C0 CE1 CE2 X β j)) + ∑ j, bMk C0 CE1 CE2 X β j) := by sorry
