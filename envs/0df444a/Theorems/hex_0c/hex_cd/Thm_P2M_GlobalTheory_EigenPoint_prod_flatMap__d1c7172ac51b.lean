-- Prove2me | Theorems.hex_0c.hex_cd.Thm_P2M_GlobalTheory_EigenPoint_prod_flatMap__d1c7172ac51b
-- name    : P2M_GlobalTheory_EigenPoint_prod_flatMap__d1c7172ac51b
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T04:10:18.927996+00:00
-- url     : https://prove2.me/theorems/0ccd2643-d8d0-5d26-b574-c611022f2227
-- title:
--   P2 M Global Theory Eigen Point prod flat Map  d1c7172ac51b: P2 M Global Theory Eigen Point prod flat Map  d1c7172ac51b
-- statement:
--   The P2 M Global Theory Eigen Point prod flat Map  d1c7172ac51b construction uses the P2 M Global Theory Eigen Point prod flat Map  d1c7172ac51b property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConclusionG6OfAllParts.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ConclusionG6OfAllParts.lean#L66-L70

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_b6.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsHeckeGaloisQOfIsHeckeGalois
import Definitions.hex_8e.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConclusionG6OfAllParts
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigenPoint
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition

theorem P2M_GlobalTheory_EigenPoint_prod_flatMap__d1c7172ac51b {α M : Type} [CommMonoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).prod = (l.map fun a => (f a).prod).prod := by sorry

alias «GlobalTheory».«EigenPoint».«prod_flatMap'» := P2M_GlobalTheory_EigenPoint_prod_flatMap__d1c7172ac51b
