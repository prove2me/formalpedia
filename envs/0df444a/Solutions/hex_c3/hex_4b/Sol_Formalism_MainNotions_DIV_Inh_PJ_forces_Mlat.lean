-- Prove2me | solution 1 for Formalism.MainNotions.DIV.Inh.PJ_forces_Mlat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:51:10.696198+00:00
-- url     : https://prove2.me/submissions/1ffa1d42-6edb-4b79-b596-4912b417d5e1

import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_66.hex_1c.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightFamilies
import Definitions.hex_65.hex_54.Def_Formalism_SharpRestriction_Divisibility_LocalNonemptiness_WeightAlgebra

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.Inh
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions
namespace Formalism.MainNotions.DIV.Inh
theorem _root_.solution {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : WeightAlgebra.PJ D B P j) (w : WeightFamilies.Wt D j)
    (h : Subsingleton (B.Cusp j (WeightAlgebra.wadd w w))) (F : B.Cusp j w) : F ∈ B.Mlat j w := by
  rw [X.Mlat_eq]
  intro la y
  obtain ⟨H, hH⟩ := X.inc_mul w w F F
  have h0 : H = 0 := Subsingleton.elim _ _
  have h1 := X.vAt_mul la y w w F F
  rw [hH, h0, map_zero, X.vAt_zero] at h1
  have ha : X.vAt la y (X.inc w F) = ⊤ := by
    by_contra hne
    exact EReal.add_ne_top hne hne h1.symm
  rw [ha]
  exact le_top
end Formalism.MainNotions.DIV.Inh
