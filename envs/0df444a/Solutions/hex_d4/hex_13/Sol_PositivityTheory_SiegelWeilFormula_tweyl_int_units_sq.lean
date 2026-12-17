-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.tweyl.int_units_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:26:25.524337+00:00
-- url     : https://prove2.me/submissions/8cae593d-9f16-44c7-837f-d301e141fec1

import Definitions.hex_76.hex_1c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SchrodingerCommutation_CommSchr
import Definitions.hex_28.hex_3d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SchrodingerCommutation_DetWeylBlockNeZero
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_c0.hex_3a.Thm_GlobalTheory_LFun_val_one
import Theorems.hex_41.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul
attribute [local simp] GlobalTheory.LFun.val_one



set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.tweyl
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
omit [NumberField F] [NumberField E]
namespace PositivityTheory.SiegelWeilFormula.tweyl
theorem _root_.solution (ε : ℤˣ) {R : Type} [CommRing R] : ((ε : ℤ) : R) * ((ε : ℤ) : R) = 1 := by
  rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
end PositivityTheory.SiegelWeilFormula.tweyl
