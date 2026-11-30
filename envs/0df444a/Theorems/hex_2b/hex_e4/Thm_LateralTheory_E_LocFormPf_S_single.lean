-- Prove2me | Theorems.hex_2b.hex_e4.Thm_LateralTheory_E_LocFormPf_S_single
-- name    : LateralTheory.E.LocFormPf.S_single
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:53:43.062157+00:00
-- url     : https://prove2.me/theorems/2be42d27-ea2e-5ae5-b4a2-44a087239e08
-- title:
--   Loc Form Pf: S single
-- statement:
--   The Loc Form Pf construction uses the S single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocFormPf.lean#L86-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LocFormPf.lean#L86-L91

import Definitions.hex_1c.hex_97.Def_Development_EtaleCohomology_EtaleSheaves_LCSurjPf
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
import Definitions.hex_0d.hex_19.Def_Development_EtaleCohomology_EtaleSheaves_LocFormPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E1Cut LateralTheory.E.LocallyConstantH0
open LateralTheory LateralTheory.E LateralTheory.E.LocFormPf

theorem LateralTheory.E.LocFormPf.S_single (q : ℕ) (i : ℤ) (V : Scheme.{0}) (ζ : Prim q Γ(V, ⊤)) (a : ULift.{1} (ZMod q)) :
    S q i V (Finsupp.single ζ a) = a • twGen i ζ := by sorry
