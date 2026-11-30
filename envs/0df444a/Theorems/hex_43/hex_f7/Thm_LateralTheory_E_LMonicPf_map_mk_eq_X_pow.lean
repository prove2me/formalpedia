-- Prove2me | Theorems.hex_43.hex_f7.Thm_LateralTheory_E_LMonicPf_map_mk_eq_X_pow
-- name    : LateralTheory.E.LMonicPf.map_mk_eq_X_pow
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:58:06.340042+00:00
-- url     : https://prove2.me/theorems/43f7da48-e4be-5f00-9767-dfa6e1efbb1d
-- title:
--   LMonic Pf: map mk eq X pow
-- statement:
--   The LMonic Pf construction uses the map mk eq X pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LMonicPf.lean#L8-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LMonicPf.lean#L8-L15

import Definitions.hex_da.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_HensIdemCut
import Definitions.hex_d4.hex_8a.Def_Development_EtaleCohomology_EtaleSheaves_LMonicPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LMonicPf

theorem LateralTheory.E.LMonicPf.map_mk_eq_X_pow {A : Type} [CommRing A] (I : Ideal A) (p : A[X]) (hp : p.Monic)
    (h : ∀ i ≠ p.natDegree, p.coeff i ∈ I) :
    p.map (Ideal.Quotient.mk I) = X ^ p.natDegree := by sorry
