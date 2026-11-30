-- Prove2me | Theorems.hex_10.hex_6a.Thm_LateralTheory_E_MVPf_pull_inj_of_iso
-- name    : LateralTheory.E.MVPf.pull_inj_of_iso
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:52:58.765626+00:00
-- url     : https://prove2.me/theorems/106a4924-aecd-56c3-85f8-00c181124e8e
-- title:
--   MVPf: pull inj of iso
-- statement:
--   The MVPf construction uses the pull inj of iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PullInjOfIso.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PullInjOfIso.lean#L20-L27

import Definitions.hex_8f.hex_d4.Def_Development_EtaleCohomology_EtaleSheaves_EtaleDegreeZeroCohomologyEquivLocallyConstantFun
import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.MVPf

theorem LateralTheory.E.MVPf.pull_inj_of_iso (R : Type) [CommRing R] {E E' : Spc} (e : E ⟶ E') [IsIso e] (F : Shv R) (n : ℤ) :
    Function.Injective (pull R e F n) := by sorry
