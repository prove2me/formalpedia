-- Prove2me | Theorems.hex_23.hex_59.Thm_Nikodym_LowerBound_gridJets_restriction_surjective
-- name    : Nikodym.LowerBound.gridJets_restriction_surjective
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-28T17:39:38.905688+00:00
-- url     : https://prove2.me/theorems/2359bfba-8c09-4563-ad0a-0e2b0766b6e0
-- title:
--   Lower Bound: grid Jets restriction surjective
-- statement:
--   Blueprint G03: every family of jets `w x ∈ Q_{I, ι x}(r)` at the grid points is the image of
--   an element of the restriction space `V_I(U)`, `U = q (r - 1) + d (q - 1)`.
--
--   Source: https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Jets.lean#L83-L92
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/LowerBound/Grid/Jets.lean#L83-L92

import Definitions.hex_e5.hex_c5.Def_Nikodym_LowerBound_Grid_Reduction
import Definitions.hex_76.hex_2c.Def_Nikodym_LowerBound_Grid_CRT
import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_fd.hex_4b.Def_Nikodym_LowerBound_Lines_Basic
import Definitions.hex_b9.hex_a2.Def_Nikodym_LowerBound_Grid_Jets
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Finset
variable {K : Type*} [Field K] {d : ℕ}
variable {F : Type*} [Field F] [Fintype F] [Algebra F K]
variable (I : Ideal (MvPolynomial (Fin d) K)) (r : ℕ)

theorem Nikodym.LowerBound.gridJets_restriction_surjective (w : ∀ x : Fin d → F, JetSpace I (liftPt x) r) :
    ∃ v ∈ restrictionSpace I (Fintype.card F * (r - 1) + d * (Fintype.card F - 1)),
      gridJetsLinearMap I r v = w := by sorry
