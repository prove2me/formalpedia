-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.ComplexMultiplicationLFunction.conjSet_of_F
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T17:23:33.002033+00:00
-- url     : https://prove2.me/submissions/fd51fe7d-62a3-42eb-acd5-22fb3a86910c

import Mathlib
import Definitions.hex_0c.hex_ce.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_LeadingConstantNeZero
import Definitions.hex_36.hex_7c.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_PeriodRelations_Bridge
import Definitions.hex_1f.hex_57.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_UniqInvOfLat
import Definitions.hex_52.hex_1d.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ConjugateSets_ConjKQ
import Definitions.hex_01.hex_87.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ConjugateSets_Record
import Theorems.hex_4b.hex_4f.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_finrank_K
import Theorems.hex_ee.hex_6b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_br_sqrt_sq
import Theorems.hex_80.hex_1e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_B5_discriminant_mod_four


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators Classical UpperHalfPlane
open NumberField IsDedekindDomain Formalism.L2.Th1.CM Neutral.HilbertClassField ReciprocityTheory.ChartRestriction.L1
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity (jL)
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5 Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.ComplexMultiplicationLFunction
open Formalism.BasicNotions (D7)
namespace Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.ComplexMultiplicationLFunction
theorem _root_.solution (hF : CMConjSetF) (D : D7) : CMConjSet D :=
  hF D.host.K D.host.d (discriminant_mod_four D) _ (br_sqrt_sq D) (br_finrank_K D) (brPhi D)
end Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.B5.ComplexMultiplicationLFunction
