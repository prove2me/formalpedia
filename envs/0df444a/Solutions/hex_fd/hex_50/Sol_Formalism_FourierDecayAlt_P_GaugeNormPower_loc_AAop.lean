-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.GaugeNormPower.loc_AAop
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T12:41:45.664365+00:00
-- url     : https://prove2.me/submissions/c41b3d29-8e6a-4e3a-acf1-ecf0953b4f97

import Definitions.hex_34.hex_be.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadAATopOfParts
import Definitions.hex_54.hex_85.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CapelliWordSumExpansion
import Definitions.hex_4f.hex_94.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TheoremPIntegralOfPlaces
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_3a.hex_26.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ContDiffHerm
import Definitions.hex_b0.hex_40.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RaisingCompactSupport
import Theorems.hex_0f.hex_bf.Thm_Formalism_FourierDecayAlt_P_GaugeNormPower_aa_closed
import Theorems.hex_ba.hex_1b.Thm_P2M_Formalism_FourierDecayAlt_P_GaugeNormPower_loc_add__4e2a56ac862d
import Theorems.hex_f2.hex_d3.Thm_Formalism_FourierDecayAlt_P_GaugeNormPower_loc_smulFun
import Theorems.hex_6c.hex_15.Thm_P2M_Formalism_FourierDecayAlt_P_GaugeNormPower_loc_zero__47e263cdb14e
import Theorems.hex_59.hex_70.Thm_Formalism_FourierDecayAlt_P_CapelliWordSumExpansion_loc_RdV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.GaugeNormPower
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.P.CapelliWordSumExpansion
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.GaugeNormPower
theorem _root_.solution {f : Mat k r → E} {g : Mat k r} (h : Loc ⊤ f g) (m : ℕ) (hm : m ≤ r) (u : ℂ) :
    Loc ⊤ (C3.AAop k r m hm u f) g := by
  refine aa_closed (fun f => Loc ⊤ f g) (fun X f hX hf => ?_) (fun _ _ h₁ h₂ => loc_add' h₁ h₂)
    (fun φ hφ f hf => loc_smulFun φ isOpen_univ hφ.contDiffOn (Set.mem_univ g) hf) loc_zero' m hm u f h
  have hf' : Loc ((⊤ : ℕ∞) + 1) f g := by rw [top_add]; exact hf
  exact loc_RdV hX hf'
end Formalism.FourierDecayAlt.P.GaugeNormPower
