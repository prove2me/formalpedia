-- Prove2me | solution 1 for GlobalTheory.HeightCounting.Up.ListModel.listPin_iff_of_untwisted
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T09:22:30.446167+00:00
-- url     : https://prove2.me/submissions/2b23915d-7c49-4871-9017-0e64dcded7a7

import Mathlib
import Definitions.hex_7b.hex_c2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistList
import Definitions.hex_12.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistOfGrid
import Definitions.hex_4b.hex_16.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NonemptyGrid
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_aa.hex_3a.Thm_GlobalTheory_Fc_Row_elim
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.ListModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.Links NumberField IsDedekindDomain GlobalTheory.ChiGrid GlobalTheory.BigTop.Fun
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
namespace GlobalTheory.HeightCounting.Up.ListModel
theorem _root_.solution {D : D7} {I : Type} (Lc : LevCh D I) (CF b : ℝ) (h : ∀ i, ¬ D.ntw.NonzeroIndexPlace i) :
    ListPin D Lc CF b ↔ ∃ G : GridData Lc ⟨1, CF, b⟩, FieldHas G (embLL0 D) :=
  ⟨fun ⟨G, a, _⟩ => ⟨G, a⟩, fun ⟨G, a⟩ => ⟨G, a, fun i hi => (h i hi).elim⟩⟩
end GlobalTheory.HeightCounting.Up.ListModel
