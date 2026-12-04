-- Prove2me | solution 2 for GlobalTheory.T.H0_weight_part_no_invariants
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:44:14.704584+00:00
-- url     : https://prove2.me/submissions/a6b88291-a44f-46e2-b7bf-84b227a22ad1

import Mathlib
import Definitions.hex_e6.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0WeightPartNoInvariants
import Mathlib
import Definitions.hex_1f.hex_ad.Def_Formalism_SharpRestriction_LevelLetterCocycles_SumRepresentations
import Definitions.hex_54.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_WeightRegularOfExt
import Definitions.hex_37.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_H0WeightPartNoInvariantsStatement
import Theorems.hex_31.hex_4a.Thm_GlobalTheory_Ggeo_WpKInv_H0_weight_part_eq_bot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ (R : Ranks) (H : Host R) (what₂ : Rows.Data R) (N : NData R H what₂) (i : N.Loc) (ρ : G H.E N.Om →* GL (Fin R.r) (N.O i)) (Dg : Subgroup (G H.E N.Om)), GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts.NoInv Dg (GlobalTheory.IndefiniteRowSideFullHecke.NoLocalInvariantsRankParts.matW N i ρ) → H0 ((Formalism.MainNotions.N.Glob.WpK N i ρ).comp Dg.subtype) = ⊥ := by
  first
  | exact (fun R H what₂ N i ρ Dg => (fun hh1 => ((GlobalTheory.Ggeo.WpKInv.H0_weight_part_eq_bot _ _ _ N i ρ Dg) hh1)))
  | (intros; exact (fun R H what₂ N i ρ Dg => (fun hh1 => ((GlobalTheory.Ggeo.WpKInv.H0_weight_part_eq_bot _ _ _ N i ρ Dg) hh1))))
  | (apply GlobalTheory.Ggeo.WpKInv.H0_weight_part_eq_bot <;> first | assumption | infer_instance)
