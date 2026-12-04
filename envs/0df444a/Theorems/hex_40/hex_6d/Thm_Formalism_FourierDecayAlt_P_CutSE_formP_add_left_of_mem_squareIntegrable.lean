-- Prove2me | Theorems.hex_40.hex_6d.Thm_Formalism_FourierDecayAlt_P_CutSE_formP_add_left_of_mem_squareIntegrable
-- name    : Formalism.FourierDecayAlt.P.CutSE.formP_add_left_of_mem_squareIntegrable
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T14:44:41.564833+00:00
-- url     : https://prove2.me/theorems/406d6d10-79a9-5201-8432-a2c4a4382d20
-- title:
--   Cut SE: form P add left of mem square Integrable
-- statement:
--   The Cut SE construction uses the form P add left of mem square Integrable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEDecayAsm.lean#L48-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CutSEDecayAsm.lean#L48-L58

import Definitions.hex_43.hex_e9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WaveOperatorLeL2Subspace
import Definitions.hex_8d.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DecayPairEstimate
import Definitions.hex_72.hex_6e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutSEDecayAsm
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
include hμ

theorem Formalism.FourierDecayAlt.P.CutSE.formP_add_left_of_mem_squareIntegrable {u1 u2 v : RadSp k r z z' π π'} (h1 : u1 ∈ squareIntegrableSmoothSubmoduleGL k r z z' π π' μ hμ)
    (h2 : u2 ∈ squareIntegrableSmoothSubmoduleGL k r z z' π π' μ hμ) (hv : v ∈ squareIntegrableSmoothSubmoduleGL k r z z' π π' μ hμ) :
    LocFacts₂ μ 0 (u1 + u2) v c = LocFacts₂ μ 0 u1 v c + LocFacts₂ μ 0 u2 v c := by sorry
