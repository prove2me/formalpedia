-- Prove2me | solution 1 for GlobalTheory.Ord2.XiCoc.sm_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T11:44:50.849738+00:00
-- url     : https://prove2.me/submissions/428e9326-d0a0-43ee-ab2b-e129a7d1c207

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_5a.hex_25.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormLeOneOfIsIntegralPadicInt
import Definitions.hex_01.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CocyclePairingLocallyConstant
import Theorems.hex_a5.hex_2a.Thm_GlobalTheory_Ord2_XiCoc_sm_add
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_fc.hex_33.Thm_GlobalTheory_NormSignInert_norm_neg
import Theorems.hex_ca.hex_18.Thm_GlobalTheory_RealWeil_Osc_sm_add
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.XiCoc
variable {Ω : Type} [Field Ω] [Algebra ℚ Ω] {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.Ord2.XiCoc
theorem _root_.solution {x y : Qbar l} {B : ℝ} (hx : ‖x‖ ≤ B) (hy : ‖y‖ ≤ B) : ‖x - y‖ ≤ B := by
  rw [sub_eq_add_neg]; exact sm_add hx (by rwa [norm_neg])
end GlobalTheory.Ord2.XiCoc
