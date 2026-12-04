-- Prove2me | Theorems.hex_21.hex_51.Thm_Formalism_FourierDecayAlt_P5_HerD_goodL_add
-- name    : Formalism.FourierDecayAlt.P5.HerD.goodL_add
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:38:15.414565+00:00
-- url     : https://prove2.me/theorems/2151505a-8a3c-5fbb-a5e0-bf8163fc2547
-- title:
--   Her D: good L add
-- statement:
--   The Her D construction uses the good L add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelOneSquareIntegrableGeneral.lean#L277-L298
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelOneSquareIntegrableGeneral.lean#L277-L298

import Definitions.hex_9e.hex_76.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DerivCombIntAllOfLevT
import Definitions.hex_04.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelOneSquareIntegrableGeneral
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerD
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt.Q Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.P5 Formalism.FourierDecayAlt.P5.HerA Formalism.FourierDecayAlt.P5.HerB Formalism.FourierDecayAlt.P5.HerC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {k r : ℕ} {z z' : Fin (2 * r + k + 1) → ℂ} {Wp Wq : Type} [NormedAddCommGroup Wp]
  [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq] [InnerProductSpace ℂ Wq] [FiniteDimensional ℂ Wp]
  [FiniteDimensional ℂ Wq] {π : Mx k r → (Wp →L[ℂ] Wp)} {π' : Mx k r → (Wq →L[ℂ] Wq)}
variable (μ : Measure (Mt k r)) [SFinite μ] (hμ : B.IsHaarOn (Glev k r (Fin.last r)) μ) (l : Fin r) (c : Fin r → ℂ)
include hμ

theorem Formalism.FourierDecayAlt.P5.HerD.goodL_add {u v : RadSp k r z z' π π'} (hu : GoodL μ l c u) (hv : GoodL μ l c v) : GoodL μ l c (u + v) := by sorry
