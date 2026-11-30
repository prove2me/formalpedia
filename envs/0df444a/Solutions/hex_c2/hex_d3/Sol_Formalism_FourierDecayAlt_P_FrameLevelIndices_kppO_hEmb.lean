-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.FrameLevelIndices.kppO_hEmb
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T20:02:52.485026+00:00
-- url     : https://prove2.me/submissions/799de1e9-7128-4d9f-9fa5-e9a12b187281

import Definitions.hex_df.hex_73.Def_Formalism_HermitianCurvature_MemParahoricTimesPrincipalCongruenceIff
import Definitions.hex_ad.hex_e0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PointwiseStabiliserParametrisationBijective
import Definitions.hex_40.hex_60.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ReductionSurjective
import Definitions.hex_c9.hex_1d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MemIntegralGlOfMiddleBlock
import Definitions.hex_7e.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LduDecompositionExists
import Definitions.hex_0b.hex_6d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameLevelIndices
import Theorems.hex_9b.hex_ab.Thm_Formalism_FourierDecayAlt_P_S3x1_gpOne
import Theorems.hex_b7.hex_cd.Thm_Formalism_FourierDecayAlt_P_S3x1_isN_iff
import Theorems.hex_e7.hex_c8.Thm_Formalism_FourierDecayAlt_P_S3x2_hEmb_map
import Theorems.hex_2c.hex_7a.Thm_Formalism_FourierDecayAlt_P_S3x2_isN_iff
import Theorems.hex_a9.hex_2f.Thm_Formalism_FourierDecayAlt_P_S3x3_det_hEmb
import Theorems.hex_d3.hex_cb.Thm_Formalism_FourierDecayAlt_P_S3x3_hEmb_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.FrameLevelIndices
open Matrix Finset
open Formalism.DoubleCosetMeasures (IsUpUni upUniG isUpUni_one)
open Formalism.FourierDecayAlt.S3
variable {o : Type} [CommRing o] [IsLocalRing o] {r k : ℕ}
namespace Formalism.FourierDecayAlt.P.FrameLevelIndices
theorem _root_.solution {h : Matrix (Fin k) (Fin k) o} (hd : IsUnit h.det)
    (hu : IsUpUni (h.map (IsLocalRing.residue o))) : KppO (hEmb r h) := by
  refine ⟨by rw [S3x3.det_hEmb]; exact hd, ?_⟩
  exact ⟨1, _, (S3x1.isN_iff _).2 (S3x1.par_one S3x1.gpOne), ⟨_, hu, rfl⟩, by
    rw [S3x3.hEmb_map, Matrix.one_mul]⟩
end Formalism.FourierDecayAlt.P.FrameLevelIndices
