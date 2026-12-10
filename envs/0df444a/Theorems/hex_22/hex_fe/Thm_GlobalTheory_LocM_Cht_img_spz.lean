-- Prove2me | Theorems.hex_22.hex_fe.Thm_GlobalTheory_LocM_Cht_img_spz
-- name    : GlobalTheory.LocM.Cht.img_spz
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-10T05:10:23.087598+00:00
-- url     : https://prove2.me/theorems/22fe1670-518e-5a09-aca4-a612964249f9
-- title:
--   Cht: img spz
-- statement:
--   The Cht construction uses the img spz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemMaximalIdealBall.lean#L233-L234
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/MemMaximalIdealBall.lean#L233-L234

import Mathlib
import Definitions.hex_e8.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MultiplicationLatticeSecond
import Definitions.hex_00.hex_70.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_OneArc
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ff.hex_d6.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemMaximalIdealBall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM GlobalTheory.LocM.Cht
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
variable {ct : At S κ p}
variable {y : DVP ct}
variable {Z : ct.Mdl} {e : Ext y}

theorem GlobalTheory.LocM.Cht.img_spz (χ : Chart Z y e) : ct.spz (imgU χ) (imgM χ) := by sorry
