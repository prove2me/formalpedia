-- Prove2me | Theorems.hex_31.hex_4a.Thm_GlobalTheory_Ggeo_WpKInv_H0_weight_part_eq_bot
-- name    : GlobalTheory.Ggeo.WpKInv.H0_weight_part_eq_bot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T18:55:54.778865+00:00
-- url     : https://prove2.me/theorems/314ae82c-afc6-4f8e-9b74-104fe2683d60
-- title:
--   Wp KInv: H0 weight part eq bot
-- statement:
--   The Wp KInv construction uses the H0 weight part eq bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/H0WeightPartNoInvariants.lean#L44-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/H0WeightPartNoInvariants.lean#L44-L56

import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_e6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0WeightPartNoInvariants
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Ggeo GlobalTheory.Ggeo.WpKInv
variable {R : Ranks} {H : Host R} {what₂ : Rows.Data R} (N : NData R H what₂)

theorem GlobalTheory.Ggeo.WpKInv.H0_weight_part_eq_bot :
    ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (i : N.Loc)
      (ρ : G H.E N.Om →* GL (Fin R.r) (N.O i)) (Dg : Subgroup (G H.E N.Om)),
      GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts.NoInv Dg (GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts.matW N i ρ) →
        H0 ((Formalism.MainNotions.N.Glob.WpK N i ρ).comp Dg.subtype) = ⊥ := by sorry
