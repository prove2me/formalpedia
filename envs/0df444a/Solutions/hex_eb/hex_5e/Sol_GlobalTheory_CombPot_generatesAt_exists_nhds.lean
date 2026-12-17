-- Prove2me | solution 1 for GlobalTheory.CombPot.generatesAt_exists_nhds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T08:44:40.865595+00:00
-- url     : https://prove2.me/submissions/0fcf9ac1-4785-4982-b108-c27f6d95f60f

import Mathlib
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueLiesUnder
import Definitions.hex_f8.hex_07.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviAtLinearCombinationPotential
import Definitions.hex_ff.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtOfDivisorRelationStatement
import Definitions.hex_d5.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAdelicMetricDivisorRelationStatement
import Definitions.hex_eb.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogNormUnitLocallyHarmonicStatement
import Definitions.hex_2e.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CombinedMetricLocalPotentialExists
import Theorems.hex_06.hex_3f.Thm_GlobalTheory_ProjVar_Var_RegC_exists_nhds
import Theorems.hex_bd.hex_14.Thm_GlobalTheory_TwistGen_exists_nhds
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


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
open CategoryTheory AlgebraicGeometry NumberField ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.Mean4O
open GlobalTheory GlobalTheory.CombPot
variable {F : Type} [Field F] [NumberField F] {Y : Var F}
namespace GlobalTheory.CombPot
theorem _root_.solution {D : Y.Dv} {x : Y.X} {f : Y.Fn} (h : D.GeneratesAt x f) :
    ∃ U : Y.X.Opens, x ∈ U ∧ ∀ y ∈ U, D.GeneratesAt y f := by
  obtain ⟨g, hg, hu⟩ := h
  obtain ⟨U, hU, hU'⟩ := hg.exists_nhds
  obtain ⟨V, hV, hV'⟩ := hu.exists_nhds
  exact ⟨U ⊓ V, ⟨hU, hV⟩, fun y hy => ⟨g, hU' y hy.1, hV' y hy.2⟩⟩
end GlobalTheory.CombPot
