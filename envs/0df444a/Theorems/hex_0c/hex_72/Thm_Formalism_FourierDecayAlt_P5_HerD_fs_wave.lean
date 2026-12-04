-- Prove2me | Theorems.hex_0c.hex_72.Thm_Formalism_FourierDecayAlt_P5_HerD_fs_wave
-- name    : Formalism.FourierDecayAlt.P5.HerD.fs_wave
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:38:00.504656+00:00
-- url     : https://prove2.me/theorems/0c72b63a-32ae-54e8-8f38-c9efbd384835
-- title:
--   Her D: fs wave
-- statement:
--   The Her D construction uses the fs wave property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelOneSquareIntegrableGeneral.lean#L418-L429
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelOneSquareIntegrableGeneral.lean#L418-L429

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

theorem Formalism.FourierDecayAlt.P5.HerD.fs_wave {W1 W2 : Module.End ℂ (RadSp k r z z' π π')} {s1 s2 : ℂ}
    (h1 : multiplicationOperator W1 (fun c _ => fsv s1 (c l))) (h2 : multiplicationOperator W2 (fun c _ => fsv s2 (c l)))
    (Φ1 Φ2 : RadSp k r z z' π π') (t : ℂ) :
    fs μ l (W1 Φ1) (W2 Φ2) c t = fsv s1 t * conj (fsv s2 t) * fs μ l Φ1 Φ2 c t := by sorry
