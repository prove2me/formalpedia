-- Prove2me | solution 1 for GlobalTheory.ThetaJetMean.L_ellVol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:15:56.564914+00:00
-- url     : https://prove2.me/submissions/b7356c38-28b5-4ac6-9629-229d4a48b796

import Mathlib
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeGaussianBoundStatement
import Definitions.hex_2e.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeanValueHolomorphicEllipsoidStatement
import Definitions.hex_7d.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeHermitianEllipsoidStatement
import Definitions.hex_c1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VolumeFundamentalDomainHermitianStatement
import Definitions.hex_3e.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicIntegralLeFundamentalDomainStatement
import Definitions.hex_49.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicContinuousIntegrableDomainStatement
import Definitions.hex_a3.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianNormTriangleInequalityStatement
import Definitions.hex_6b.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaJetMeanL2Bound
import Theorems.hex_0a.hex_00.Thm_P2M_GlobalTheory_T_volume_hermitian_ellipsoid__10fbfd1c1499


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.ThetaJetMean
namespace GlobalTheory.ThetaJetMean
theorem _root_.solution (g : ℕ) (Hm : Matrix (Fin g) (Fin g) ℂ) (r : ℝ) (hH : Hm.PosDef) (hr : 0 < r) :
    volume {w : Fin g → ℂ | (w ⬝ᵥ Hm.mulVec (star w)).re < r ^ 2} =
      ENNReal.ofReal (Real.pi ^ g * r ^ (2 * g) / (g.factorial * Hm.det.re)) :=
  GlobalTheory.T.volume_hermitian_ellipsoid' g Hm r hH hr
end GlobalTheory.ThetaJetMean
