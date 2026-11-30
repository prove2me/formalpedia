-- Prove2me | Theorems.hex_16.hex_20.Thm_LateralTheory_E_ShiftLvlPf_sub_of_iso
-- name    : LateralTheory.E.ShiftLvlPf.sub_of_iso
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:00:03.463045+00:00
-- url     : https://prove2.me/theorems/1620722a-094b-579c-a2d4-2a3ddbc0a3c1
-- title:
--   Shift Lvl Pf: sub of iso
-- statement:
--   The Shift Lvl Pf construction uses the sub of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ShiftLvlPf.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ShiftLvlPf.lean#L28-L32

import Definitions.hex_25.hex_55.Def_Development_EtaleCohomology_EtaleSheaves_CechFiltPf
import Definitions.hex_7c.hex_df.Def_Development_EtaleCohomology_EtaleSheaves_ShiftLvlPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.ShiftLvlPf
universe u v
variable {C : Type u} [Category.{v} C] [Abelian C]

theorem LateralTheory.E.ShiftLvlPf.sub_of_iso {K K' : CochainComplex C ℤ} (L : CochainComplex C ℤ) (n : ℤ) (e : K ≅ K')
    (h : Subsingleton (CohomologyClass K' L n)) : Subsingleton (CohomologyClass K L n) := by sorry
