-- Prove2me | Theorems.hex_00.hex_3a.Thm_GlobalTheory_HilbGlue_idealSheaf_ext_of_openImmersions
-- name    : GlobalTheory.HilbGlue.idealSheaf_ext_of_openImmersions
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T19:11:28.130131+00:00
-- url     : https://prove2.me/theorems/003add2a-7060-5c9a-84ac-c69e2cf7e767
-- title:
--   Hilb Glue: ideal Sheaf ext of open Immersions
-- statement:
--   The Hilb Glue construction uses the ideal Sheaf ext of open Immersions property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertPointEqOfOpenCover.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HilbertPointEqOfOpenCover.lean#L10-L27

import Mathlib
import Definitions.hex_d6.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHilbRep
import Definitions.hex_f0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComapEqKerIff
import Definitions.hex_96.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HilbertPointEqOfOpenCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits GlobalTheory.HilbertSch GlobalTheory.HilbGlue
set_option autoImplicit false
open GlobalTheory GlobalTheory.HilbGlue

theorem GlobalTheory.HilbGlue.idealSheaf_ext_of_openImmersions {P : Scheme.{0}} {ι : Type*} {X : ι → Scheme.{0}}
    (f : ∀ i, X i ⟶ P) [∀ i, IsOpenImmersion (f i)] (hf : ∀ x : P, ∃ i y, f i y = x)
    (I J : P.IdealSheafData) (h : ∀ i, I.comap (f i) = J.comap (f i)) : I = J := by sorry
