-- Prove2me | solution 1 for GlobalTheory.Mean4O.Setup.Core.posAt_hm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T06:49:03.744811+00:00
-- url     : https://prove2.me/submissions/4df92ee4-6c98-4070-b58e-d0867915fb9b

import Mathlib
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_ca.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NotIsBettiZero
import Definitions.hex_8e.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ReferenceMetricMulDualEqOne
import Theorems.hex_69.hex_09.Thm_GlobalTheory_Mean4O_posAt_of_posSet
import Theorems.hex_fa.hex_fa.Thm_GlobalTheory_Mean4O_Setup_CoreWith_hm_eq
import Theorems.hex_0c.hex_8d.Thm_GlobalTheory_ShFam_posSet_metsOf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4
open GlobalTheory GlobalTheory.Mean4O
open GlobalTheory.Mean4O.Setup
variable {D : D7} (O : Setup D)
open GlobalTheory.Mean4O.Setup.Core
variable {O} (h : O.Core) (c : O.s.Comp) (σ : D.what₂.LL →+* ℂ)
include h
namespace GlobalTheory.Mean4O.Setup.Core
theorem _root_.solution (R : Option ℝ) (n : Letter O.S.Dw → ℤ) (z : Pts (O.var c) σ) : PosAt (O.met.hm c R σ n) z := by
  obtain ⟨x, P, h⟩ := h
  rw [h.hm_eq]
  exact posAt_of_posSet (posSet_metsOf x O.Φ c R σ n) z
end GlobalTheory.Mean4O.Setup.Core
