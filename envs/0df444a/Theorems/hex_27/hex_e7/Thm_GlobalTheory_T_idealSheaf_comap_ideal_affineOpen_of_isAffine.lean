-- Prove2me | Theorems.hex_27.hex_e7.Thm_GlobalTheory_T_idealSheaf_comap_ideal_affineOpen_of_isAffine
-- name    : GlobalTheory.T.idealSheaf_comap_ideal_affineOpen_of_isAffine
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:12:12.265572+00:00
-- url     : https://prove2.me/theorems/27e7522e-844b-5afa-af42-772215f14f6f
-- title:
--   T: ideal Sheaf comap ideal affine Open of is Affine
-- statement:
--   The T construction uses the ideal Sheaf comap ideal affine Open of is Affine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealSheafComapIdealAffineOpenOfIsAffineStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdealSheafComapIdealAffineOpenOfIsAffineStatement.lean#L7-L8

import Mathlib
import Definitions.hex_09.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafComapIdealAffineOpenOfIsAffine
import Mathlib
import Definitions.hex_73.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafDataComapIdealTopOfIsAffine
import Definitions.hex_3c.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdealSheafComapIdealAffineOpenOfIsAffineStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.idealSheaf_comap_ideal_affineOpen_of_isAffine : ∀ {X Y : Scheme.{0}} [IsAffine Y] (f : X ⟶ Y) (K : Y.IdealSheafData) (W : X.affineOpens), (K.comap f).ideal W = Ideal.map (f.appLE ⊤ W (by simp)).hom (K.ideal ⟨⊤, isAffineOpen_top Y⟩) := by sorry
