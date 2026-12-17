-- Prove2me | solution 1 for GlobalTheory.T.toroidal_point_number_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:55:18.891563+00:00
-- url     : https://prove2.me/submissions/da1b5995-e50d-4e15-9fe8-f796b2711162

import Mathlib
import Definitions.hex_f2.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalPointNumberField
import Mathlib
import Definitions.hex_b4.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StepLatZero
import Definitions.hex_39.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalPointNumberFieldStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_5a.hex_38.Thm_GlobalTheory_ModelPointExt_exists_integral_extension
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.ShFam.Pad AlgebraicGeometry CategoryTheory
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Datum H} {l : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Level H} {Xo : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Moduli Dw l} {c : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Coeff l} (Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c (algebraMap (𝓞 c.F) c.F)) (K : Type) [Field K] [NumberField K] (jF : c.F →+* K) (yK : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp K ⟶ GlobalTheory.Toroidal.gen Z), yK ≫ GlobalTheory.Toroidal.genStr Z = ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap jF → ∃ yO : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Sp (𝓞 K) ⟶ Z.X, ReciprocityTheory.ChartRestriction.G.Geo.Tor.spMap (algebraMap (𝓞 K) K) ≫ yO = yK ≫ GlobalTheory.Toroidal.genι Z := by
  first | exact @GlobalTheory.ModelPointExt.exists_integral_extension | exact GlobalTheory.ModelPointExt.exists_integral_extension | (intros; apply GlobalTheory.ModelPointExt.exists_integral_extension <;> assumption)
end _root_.GlobalTheory.T
