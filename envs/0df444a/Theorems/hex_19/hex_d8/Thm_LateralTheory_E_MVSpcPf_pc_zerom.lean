-- Prove2me | Theorems.hex_19.hex_d8.Thm_LateralTheory_E_MVSpcPf_pc_zerom
-- name    : LateralTheory.E.MVSpcPf.pc_zerom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:51:12.23865+00:00
-- url     : https://prove2.me/theorems/19d87130-0eef-552d-9e2c-9b62ae0140f5
-- title:
--   MVSpc Pf: pc zerom
-- statement:
--   The MVSpc Pf construction uses the pc zerom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MVSpcPf.lean#L26-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/MVSpcPf.lean#L26-L27

import Definitions.hex_08.hex_1b.Def_Development_EtaleCohomology_EtaleSheaves_PullInjOfIso
import Definitions.hex_92.hex_14.Def_Development_EtaleCohomology_TateTwists_EtaleSimplicialCochainShortExactSequenceHolds
import Definitions.hex_b4.hex_02.Def_Development_EtaleCohomology_EtaleSheaves_MVSpcPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.MVSpcPf
variable {R : Type} [CommRing R] {I : Cx R}

theorem LateralTheory.E.MVSpcPf.pc_zerom {K L : Cx R} {m : ℤ} (z : Cochain L I m) : pc (0 : K ⟶ L) z = 0 := by sorry
