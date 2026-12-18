-- Prove2me | solution 1 for GlobalTheory.HeightCounting.Up.GridModel.not_gridPin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T09:02:17.557628+00:00
-- url     : https://prove2.me/submissions/7256613d-657a-42e1-9ab0-663b10888022

import Mathlib
import Definitions.hex_5d.hex_dc.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistGrid
import Definitions.hex_8b.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NonemptyGridDataIff
import Definitions.hex_12.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SettingsFormsExistOfGrid
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_d2.hex_cd.Thm_GlobalTheory_ChiGridModel_isEmpty_gridData
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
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
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.Up GlobalTheory.HeightCounting.Up.GridModel
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.L2 Formalism.L2.Host Formalism.IndefR.Links NumberField IsDedekindDomain GlobalTheory.ChiGrid GlobalTheory.BigTop.Fun
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.HeightCounting.Up.GridModel
theorem _root_.solution {D : D7} {I : Type} (Lc : LevCh D I) (CF b : ℝ) (h : q0 D = D.host.g 0) : ¬ GridPin D Lc CF b :=
  fun ⟨G, _⟩ => (GlobalTheory.ChiGridModel.isEmpty_gridData Lc _ h).false G
end GlobalTheory.HeightCounting.Up.GridModel
