-- Prove2me | Theorems.hex_22.hex_79.Thm_GlobalTheory_ResidualRankCount_prod_map_flatMap
-- name    : GlobalTheory.ResidualRankCount.prod_map_flatMap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T01:46:34.458127+00:00
-- url     : https://prove2.me/theorems/22794c74-3e3c-5b9f-87d6-c1482b18099b
-- title:
--   Residual Rank Count: prod map flat Map
-- statement:
--   The Residual Rank Count construction uses the prod map flat Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ResidueCountOfSsRank.lean#L89-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ResidueCountOfSsRank.lean#L89-L93

import Mathlib
import Definitions.hex_0f.hex_dd.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_HeckeCharEqOfLAdicRealisation
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IrrTransferAbsIrrStatement
import Definitions.hex_28.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ImportsSide
import Definitions.hex_96.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsCompEq
import Definitions.hex_3d.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ResidueCountOfSsRank
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.ConjugateSelfDual Formalism.MainNotions Formalism.MainNotions.N Polynomial NumberField IsDedekindDomain ReciprocityTheory.Gal GlobalTheory.StringRepresentationDecomposition
noncomputable section
open GlobalTheory GlobalTheory.ResidualRankCount

theorem GlobalTheory.ResidualRankCount.prod_map_flatMap {α β M : Type} [CommMonoid M] (l : List α) (f : α → List β) (F : β → M) :
    ((l.flatMap f).map F).prod = (l.map fun a => ((f a).map F).prod).prod := by sorry
