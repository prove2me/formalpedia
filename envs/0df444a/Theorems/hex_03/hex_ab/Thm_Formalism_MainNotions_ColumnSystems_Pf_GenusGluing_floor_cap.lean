-- Prove2me | Theorems.hex_03.hex_ab.Thm_Formalism_MainNotions_ColumnSystems_Pf_GenusGluing_floor_cap
-- name    : Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.floor_cap
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T04:51:14.652991+00:00
-- url     : https://prove2.me/theorems/03ab8bf0-945c-5547-9b28-16eb7f7c557f
-- title:
--   Genus Gluing: floor cap
-- statement:
--   The Genus Gluing construction uses the floor cap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXPH.lean#L11-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/StandardPolynomials/ColXPH.lean#L11-L47

import Definitions.hex_ca.hex_ff.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColsS
import Definitions.hex_3d.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXCnt
import Definitions.hex_5c.hex_2a.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXSeg
import Definitions.hex_5f.hex_68.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_ColXPH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.GenusGluing
open Formalism.MainNotions.G MvPolynomial Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.ColumnSystems.Pf.Col

theorem Formalism.MainNotions.ColumnSystems.Pf.GenusGluing.floor_cap {s r : ℕ} (p : ℕ) (S : SegData s) (b : SegBlock s r) (mu : ℝ) (L0 : ℕ)
    (hL : ∀ l : Fin s, (l : ℕ) < S.sigma → (l : ℕ) < L0)
    (hw : ∀ l : Fin s, (l : ℕ) < S.sigma → b.w l ≤ coarseA p S b l)
    (ho : ∀ l : Fin s, S.sigma ≤ (l : ℕ) → b.o l ≤ coarseA p S b l) :
    ⌊((cap p S b L0 : ℤ) : ℝ) - mu⌋ =
      ⌊((S.A0 p : ℤ) : ℝ) - mu⌋ - (∑ l : Fin s, (if (l : ℕ) < S.sigma then (b.sg l : ℤ) else 0)) +
        ∑ l : Fin s, (if 2 * (l : ℕ) + 2 ≤ 2 * L0 + 1 then
          ((coarseA p S b l - (if (l : ℕ) < S.sigma then b.w l else b.o l) : ℕ) : ℤ) else 0) := by sorry
