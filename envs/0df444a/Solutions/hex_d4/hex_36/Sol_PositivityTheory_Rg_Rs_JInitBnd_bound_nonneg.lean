-- Prove2me | solution 1 for PositivityTheory.Rg.Rs.JInitBnd.bound_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-08T17:07:20.834381+00:00
-- url     : https://prove2.me/submissions/4015c7f2-c4d5-4b4d-be37-dd641c067c93

import Definitions.hex_ee.hex_1f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_ExpNegGlue
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_b2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermModerateGrowth
import Definitions.hex_2e.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UniformInitialGrowth_InitBnd
import Theorems.hex_a0.hex_16.Thm_PositivityTheory_Rg_Rs_JInitBnd_sum_bound
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_dc.hex_76.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.JInitBnd
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace PositivityTheory.Rg.Rs.JInitBnd
theorem _root_.solution (x : Fin n → ℝ) (t₀ : ℝ) (hx : ∀ r, -t₀ ≤ An.sr x r) :
    0 ≤ ∑ r ∈ Finset.range n, An.sr x r + 2 * (n : ℝ) * t₀ :=
  (Finset.sum_nonneg fun _ _ => abs_nonneg _).trans (sum_bound x t₀ hx)
end PositivityTheory.Rg.Rs.JInitBnd
