-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.EtaleIntegralityFacts.DB.add
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T01:59:20.426125+00:00
-- url     : https://prove2.me/submissions/cf60c393-8252-44cf-9b44-54bc61a736f2

import Definitions.hex_52.hex_3f.Def_Formalism_HermitianCurvature_StatementG
import Definitions.hex_fa.hex_ac.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhaseFunctionCriticalPoints
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_75.hex_a1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RemainderNormLeStrictUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_bd.hex_ef.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StandardCharacterExists
import Definitions.hex_ff.hex_cb.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FourierUniquenessMirabolic
import Definitions.hex_db.hex_02.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WeakApproximationGL
import Definitions.hex_89.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WhittakerVanishingImpliesZero
import Definitions.hex_d3.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CuspidalIrreducibleSubrep
import Definitions.hex_69.hex_bd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PhaseFunctionDerivatives
import Definitions.hex_fc.hex_5f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EtaleIntegralityFacts
import Theorems.hex_ad.hex_ba.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_of_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.EtaleIntegralityFacts
open Filter Topology
variable {E F G H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup H] [NormedSpace ℝ H]
namespace Formalism.FourierDecayAlt.P.EtaleIntegralityFacts
namespace DB
theorem _root_.solution {q : ℕ} {f g : E → F} {u : E} {S₁ S₂ P : ℝ} (hf : DB q f u S₁ P) (hg : DB q g u S₂ P) :
    DB q (fun v => f v + g v) u (S₁ + S₂) P := by
  refine ⟨hf.1.add hg.1, fun j hj => ?_⟩
  have hj' : (j : WithTop ℕ∞) ≤ q := by exact_mod_cast hj
  have e : iteratedFDeriv ℝ j (fun v => f v + g v) u = iteratedFDeriv ℝ j f u + iteratedFDeriv ℝ j g u :=
    iteratedFDeriv_add_apply (hf.1.of_le hj') (hg.1.of_le hj')
  rw [e, add_mul]
  exact (norm_add_le _ _).trans (add_le_add (hf.2 j hj) (hg.2 j hj))
end DB
end Formalism.FourierDecayAlt.P.EtaleIntegralityFacts
