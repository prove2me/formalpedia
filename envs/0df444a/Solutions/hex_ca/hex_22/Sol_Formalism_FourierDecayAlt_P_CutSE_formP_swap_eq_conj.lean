-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.CutSE.formP_swap_eq_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T14:45:19.726627+00:00
-- url     : https://prove2.me/submissions/f51b3e55-f178-4e76-9bd0-1b2a184fb33f

import Definitions.hex_43.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveOperatorLeL2Subspace
import Definitions.hex_8d.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DecayPairEstimate
import Definitions.hex_72.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEDecayAsm
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_28.hex_0b.Thm_Formalism_FourierDecayAlt_TL_PT_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Topology
open scoped Matrix ComplexConjugate
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.CutSE
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
  Formalism.FourierDecayAlt.P5.HerD
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable (μ : Measure (Mt k r)) [SFinite μ] (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ) (c : Fin r → ℂ)
namespace Formalism.FourierDecayAlt.P.CutSE
theorem _root_.solution (u v : RadSp k r z z' π π') : LocFacts₂ μ 0 v u c = conj (LocFacts₂ μ 0 u v c) := by
  unfold LocFacts₂
  rw [← integral_conj]
  congr 1; funext c'
  rw [pairAt_swap, map_mul]
  congr 1
  exact (Complex.conj_ofReal _).symm
end Formalism.FourierDecayAlt.P.CutSE
