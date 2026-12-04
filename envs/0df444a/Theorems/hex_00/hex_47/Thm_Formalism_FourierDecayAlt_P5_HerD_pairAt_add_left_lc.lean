-- Prove2me | Theorems.hex_00.hex_47.Thm_Formalism_FourierDecayAlt_P5_HerD_pairAt_add_left_lc
-- name    : Formalism.FourierDecayAlt.P5.HerD.pairAt_add_left_lc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T04:17:34.005716+00:00
-- url     : https://prove2.me/theorems/004710cd-66b5-5b6a-87c8-67a09bf40071
-- title:
--   Her D: pair At add left lc
-- statement:
--   The Her D construction uses the pair At add left lc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelOneSquareIntegrableGeneral.lean#L264-L274
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LevelOneSquareIntegrableGeneral.lean#L264-L274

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

theorem Formalism.FourierDecayAlt.P5.HerD.pairAt_add_left_lc {u1 u2 v : RadSp k r z z' π π'} (h1 : u1 ∈ lcSub k r z z' π π')
    (h2 : u2 ∈ lcSub k r z z' π π') (hv : v ∈ lcSub k r z z' π π') (p : Fin r → ℂ) :
    pairAt μ (u1 + u2) v p = pairAt μ u1 v p + pairAt μ u2 v p := by sorry
