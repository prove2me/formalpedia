-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBL.nv_of_cv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T21:52:38.009778+00:00
-- url     : https://prove2.me/submissions/5d649763-c747-40b0-a2d5-c1c802a4c04b

import Definitions.hex_82.hex_1c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveLocalBuiltPlaces
import Definitions.hex_d9.hex_f2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PbFormPos
import Definitions.hex_24.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBGWaveMain
import Definitions.hex_64.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GramLocSetCApp
import Definitions.hex_37.hex_9e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBFCstmt
import Definitions.hex_2d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ExistsNormBoundThreeFamilies
import Theorems.hex_1e.hex_b2.Thm_Formalism_FourierDecayAlt_P_PBG_nice_of_cpt
import Theorems.hex_80.hex_d9.Thm_Formalism_FourierDecayAlt_P_PBL_common_eps
import Theorems.hex_60.hex_9d.Thm_Formalism_FourierDecayAlt_P_PBL_nice_mono
import Theorems.hex_fa.hex_61.Thm_Formalism_FourierDecayAlt_P_PBL_nice_of_cpt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBL
open Formalism.FourierDecayAlt NumberField MeasureTheory Formalism.QuantumDeterminants Formalism.FourierDecayAlt.P.PBD
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {k ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]
variable {S : Type} {Bs : B.RealPlaceData k ρ Wp Wq}
namespace Formalism.FourierDecayAlt.P.PBL
theorem _root_.solution [Fintype (Wd.Ix S)] {x : Wd.Ix S → B.Mat k ρ → (Wq →L[ℂ] Wp)} (hx : CV Bs x) :
    ∃ ε, 0 < ε ∧ NV Bs ε x :=
  common_eps (fun e ε => JC.NiceCoef Bs ε (x e)) (fun e ε ε' h _ h' => nice_mono h h') fun e => nice_of_cpt (hx e)
end Formalism.FourierDecayAlt.P.PBL
