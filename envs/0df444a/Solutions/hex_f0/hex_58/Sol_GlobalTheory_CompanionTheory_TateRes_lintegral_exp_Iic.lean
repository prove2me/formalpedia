-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.TateRes.lintegral_exp_Iic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:06:21.532625+00:00
-- url     : https://prove2.me/submissions/767693bd-2b65-4b10-af06-884a65f5949a

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_17.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
import Theorems.hex_c6.hex_1b.Thm_CompanionTheory_SWFin_le
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_a4.hex_0e.Thm_PI_VolStabS_HasDens_le
import Theorems.hex_ae.hex_aa.Thm_ReciprocityTheory_L2DbarEstimates_CkR_ofReal


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global GroundTheory.Global.IdeleGroup PositivityTheory.Rg.Base1
open scoped ENNReal NNReal NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateRes
variable {F : Type} [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.TateRes
theorem _root_.solution (M : ℝ) :
    ∫⁻ z in Set.Iic M, ENNReal.ofReal (Real.exp z) = ENNReal.ofReal (Real.exp M) := by
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_exp_Iic M)
    (Eventually.of_forall fun z => (Real.exp_pos z).le), integral_exp_Iic]
end GlobalTheory.CompanionTheory.TateRes
