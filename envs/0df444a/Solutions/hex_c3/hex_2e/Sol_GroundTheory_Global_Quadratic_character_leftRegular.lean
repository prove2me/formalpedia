-- Prove2me | solution 1 for GroundTheory.Global.Quadratic.character_leftRegular
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:12:14.945811+00:00
-- url     : https://prove2.me/submissions/c6f01fa9-7dd4-44d0-8f49-b14bf6f55b27

import Mathlib
import Definitions.hex_3f.hex_a4.Def_GroundTheory_GlobalFields_AnalyticClassNumber_DirichletHeckeCorrespondence
import Definitions.hex_d9.hex_7b.Def_GroundTheory_GlobalFields_Artin_OneDimL
import Definitions.hex_e5.hex_85.Def_GroundTheory_GlobalFields_Artin_OneDimExistence
import Definitions.hex_a2.hex_2b.Def_GroundTheory_GlobalFields_Artin_AbelianHecke
import Definitions.hex_96.hex_23.Def_GroundTheory_GlobalFields_Artin_Regular
import Definitions.hex_56.hex_9c.Def_GroundTheory_GlobalFields_AnalyticClassNumber_ClassNumberFormula
import Definitions.hex_c1.hex_b6.Def_GroundTheory_LocalFields_ArtinConductor
import Definitions.hex_0d.hex_43.Def_GroundTheory_GlobalFields_AnalyticClassNumber_Quadratic
import Theorems.hex_ab.hex_87.Thm_GroundTheory_Global_Quadratic_galChar_apply_of_ne_one
import Theorems.hex_8e.hex_b5.Thm_GroundTheory_Global_Quadratic_galChar_one_apply
import Theorems.hex_a7.hex_f9.Thm_GroundTheory_LocalField_FormalGroup_Hom_one_apply
import Theorems.hex_8d.hex_df.Thm_GroundTheory_LocalField_character_leftRegular


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain Filter Topology Complex NumberField.InfinitePlace NumberField.Units
open scoped Real
open GroundTheory GroundTheory.Global
open GroundTheory.Global.Quadratic
variable (K : Type) [Field K] [NumberField K] [Algebra.IsQuadraticExtension ℚ K]
namespace GroundTheory.Global.Quadratic
theorem _root_.solution :
    (Representation.leftRegular ℂ Gal(K/ℚ)).character =
      1 + fun σ ↦ ((galChar K σ : ℂˣ) : ℂ) := by
  classical
  have := Fintype.ofFinite Gal(K/ℚ)
  funext σ
  rw [GroundTheory.LocalField.character_leftRegular, Fintype.card_eq_nat_card, card_gal, Pi.add_apply,
    Pi.one_apply]
  by_cases hσ : σ = 1
  · subst hσ
    rw [if_pos rfl, galChar_one_apply]
    norm_num
  · rw [if_neg hσ, galChar_apply_of_ne_one K hσ]
    norm_num
end GroundTheory.Global.Quadratic
