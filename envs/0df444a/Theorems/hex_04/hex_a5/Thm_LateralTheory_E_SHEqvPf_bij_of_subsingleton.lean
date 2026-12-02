-- Prove2me | Theorems.hex_04.hex_a5.Thm_LateralTheory_E_SHEqvPf_bij_of_subsingleton
-- name    : LateralTheory.E.SHEqvPf.bij_of_subsingleton
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:39:42.045855+00:00
-- url     : https://prove2.me/theorems/04a5a29e-2cc9-5fee-81d7-090293acc72a
-- title:
--   SHEqv Pf: bij of subsingleton
-- statement:
--   The SHEqv Pf construction uses the bij of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHEqvPf.lean#L37-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SHEqvPf.lean#L37-L39

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_16.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_SHEqvPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.SHEqvPf
open LateralTheory.E.t_E3Cut

theorem LateralTheory.E.SHEqvPf.bij_of_subsingleton {M N : Type*} [AddCommGroup M] [AddCommGroup N] [Subsingleton M] [Subsingleton N]
    (g : M →+ N) : Function.Bijective g := by sorry
