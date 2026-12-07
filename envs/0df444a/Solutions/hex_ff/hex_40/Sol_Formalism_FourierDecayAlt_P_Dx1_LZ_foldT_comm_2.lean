-- Prove2me | solution 2 for Formalism.FourierDecayAlt.P.Dx1.LZ.foldT_comm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T20:48:47.416848+00:00
-- url     : https://prove2.me/submissions/5b079df7-6214-446e-b94b-7aa92ee3ccb2

import Definitions.hex_ac.hex_9f.Def_Formalism_HermitianCurvature_StatementD
import Definitions.hex_50.hex_45.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SumDualVectorEqZeta
import Definitions.hex_cd.hex_3a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RestrictionIrrelevantDoubleLevelOperator
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_58.hex_b4.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OperatorPreservesFusionForms
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Theorems.hex_75.hex_dc.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_good_Tc
import Theorems.hex_72.hex_d1.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_comm_Tc
import Theorems.hex_ce.hex_be.Thm_Formalism_FourierDecayAlt_P_Dx1_LZ_smooth_foldT

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.FourierDecayAlt.D Formalism.REAL Formalism.QuantumDeterminants MeasureTheory
open scoped ComplexConjugate Matrix
open Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.Dx1 Formalism.FourierDecayAlt.P.Dx1.LZ
noncomputable section
open Formalism.FourierDecayAlt.Q
variable {k r : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.FourierDecayAlt.P.Dx1.LZ
theorem _root_.solution (s : ℂ) (a : C.Letter) : ∀ (L : List C.Letter) {f : Mx k r → E},
    SmoothLev k r 0 Set.univ f → ∀ g ∈ Glev k r 0 ∩ Set.univ,
      foldT k r s L (Tc k r s (a.2 : ℂ) f) g = Tc k r s (a.2 : ℂ) (foldT k r s L f) g
  | [], _, _, _, _ => rfl
  | b :: L, f, hf, g, hg => by
    show Tc k r s (b.2 : ℂ) (foldT k r s L (Tc k r s (a.2 : ℂ) f)) g =
      Tc k r s (a.2 : ℂ) (Tc k r s (b.2 : ℂ) (foldT k r s L f)) g
    rw [(good_Tc s (b.2 : ℂ)).loc _ _ (solution s a L hf) g hg]
    exact comm_Tc s _ _ (smooth_foldT s L hf) hg
end Formalism.FourierDecayAlt.P.Dx1.LZ
