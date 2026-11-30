-- Prove2me | Theorems.hex_20.hex_f6.Thm_LateralTheory_E_DescEqvPf_loc_coprod
-- name    : LateralTheory.E.DescEqvPf.loc_coprod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T21:29:58.92933+00:00
-- url     : https://prove2.me/theorems/20f6aa9f-01ac-53f3-991a-e858df5f9b42
-- title:
--   Desc Eqv Pf: loc coprod
-- statement:
--   The Desc Eqv Pf construction uses the loc coprod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DescEqvPf.lean#L108-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DescEqvPf.lean#L108-L122

import Definitions.hex_4a.hex_7d.Def_Development_EtaleCohomology_EtaleSheaves_ClsBiprodEqZero
import Definitions.hex_02.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_LeafCover2Of
import Definitions.hex_f3.hex_8d.Def_Development_EtaleCohomology_EtaleSheaves_LeafKunEmptyPf
import Definitions.hex_82.hex_1d.Def_Development_EtaleCohomology_EtaleSheaves_DescEqvPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC CochainComplex.HomComplex
open LateralTheory LateralTheory.E LateralTheory.E.DescEqvPf
variable {R : Type} [CommRing R]

theorem LateralTheory.E.DescEqvPf.loc_coprod (U V : Spc) : LateralTheory.E.D2.LocCover (coprod.inl : U ⟶ U ⨿ V) coprod.inr := by sorry
