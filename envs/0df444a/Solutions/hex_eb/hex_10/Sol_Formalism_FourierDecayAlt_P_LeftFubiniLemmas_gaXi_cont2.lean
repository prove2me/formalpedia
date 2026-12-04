-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.LeftFubiniLemmas.gaXi_cont2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T00:57:51.234356+00:00
-- url     : https://prove2.me/submissions/9a8463f6-0b2b-4b9a-ac89-a09a6f4ff0c2

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
import Theorems.hex_47.hex_0d.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_zjH_cont
import Theorems.hex_b1.hex_b7.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_zjH_inv_cont
import Theorems.hex_fd.hex_7b.Thm_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_mMap_cont
import Theorems.hex_8f.hex_12.Thm_Formalism_FourierDecayAlt_P_Dx2_SplitF_rn_cont
import Theorems.hex_fa.hex_fd.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_comp
import Theorems.hex_9e.hex_93.Thm_Formalism_FourierDecayAlt_P_NFx1_TC_CD_comp
import Theorems.hex_6f.hex_c7.Thm_Formalism_FourierDecayAlt_P_PBM_rn_inv
import Theorems.hex_93.hex_38.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_comp
import Theorems.hex_58.hex_ec.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Good_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Filter Topology
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}
namespace Formalism.FourierDecayAlt.P.LeftFubiniLemmas
theorem _root_.solution (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ) (Z : G.Mat 0) :
    Continuous (fun q : U.Xi k p 0 ρ σ × B.Mat k ρ => U.gaXi k ρ σ d q.1 Z q.2) := by
  have hR := Formalism.FourierDecayAlt.P.Dx2.SplitF.rn_cont (k := k) (p + 0) ρ
  have e : (fun q : U.Xi k p 0 ρ σ × B.Mat k ρ => U.gaXi k ρ σ d q.1 Z q.2) =
      fun q => U.Rn k (p + 0) ρ (-q.1.1.1) * U.mMap k (p + 0) ρ (U.ZjH σ d q.1.2 Z) q.2 * U.Rn k (p + 0) ρ q.1.1.2 := by
    funext q
    rw [U.gaXi, Formalism.FourierDecayAlt.P.PBM.rn_inv]
  rw [e]
  refine ((hR.comp (continuous_neg.comp (continuous_fst.comp (continuous_fst.comp continuous_fst)))).matrix_mul ?_).matrix_mul
    (hR.comp (continuous_snd.comp (continuous_fst.comp continuous_fst)))
  exact mMap_cont ((zjH_cont σ d Z).comp (continuous_snd.comp continuous_fst))
    ((zjH_inv_cont σ d Z).comp (continuous_snd.comp continuous_fst)) (fun _ => rfl) continuous_snd
end Formalism.FourierDecayAlt.P.LeftFubiniLemmas
