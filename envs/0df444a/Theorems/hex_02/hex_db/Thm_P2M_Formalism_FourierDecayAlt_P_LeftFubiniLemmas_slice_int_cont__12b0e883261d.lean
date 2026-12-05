-- Prove2me | Theorems.hex_02.hex_db.Thm_P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_slice_int_cont__12b0e883261d
-- name    : P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_slice_int_cont__12b0e883261d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:49:03.731222+00:00
-- url     : https://prove2.me/theorems/02dbff7b-8060-519e-9e96-e03479dd475c
-- title:
--   P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas slice int cont  12b0e883261d: P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas slice int cont  12b0e883261d
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas slice int cont  12b0e883261d construction uses the P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas slice int cont  12b0e883261d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AestronglyMeasurableGermIntegrand.lean#L156-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/AestronglyMeasurableGermIntegrand.lean#L156-L162

import Definitions.hex_1d.hex_77.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBZero
import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_88.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralAeConvergenceContinuity
import Definitions.hex_47.hex_20.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NormDiagonalEntryDilationGeneratorLeOne
import Definitions.hex_3a.hex_c0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AestronglyMeasurableGermIntegrand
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
variable {k p ρ : ℕ} {Wp Wq : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [NormedAddCommGroup Wq]
  [InnerProductSpace ℂ Wq]

theorem P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_slice_int_cont__12b0e883261d (σ : Equiv.Perm (Fin p)) (d : Fin p → ℂ) (hd : ∀ i, d i ≠ 0)
    (H : B.Mat k (p + ρ) → (Wq →L[ℂ] Wp)) (hHc : ContinuousOn H {x | x ∈ B.GV k (p + ρ) ∧ U.DjU k p ρ x ≠ 0})
    (z0 z0' : Fin (2 * (p + ρ) + k + 1) → ℂ) (Z : G.Mat 0) (γ : B.Mat k ρ) (hγ : γ ∈ B.GV k ρ) :
    Continuous (fun ξ : U.Xi k p 0 ρ σ => U.psiStar k ρ σ z0 z0' ξ • H (U.gaXi k ρ σ d ξ Z γ)) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LeftFubiniLemmas».«slice_int_cont'» := P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_slice_int_cont__12b0e883261d
