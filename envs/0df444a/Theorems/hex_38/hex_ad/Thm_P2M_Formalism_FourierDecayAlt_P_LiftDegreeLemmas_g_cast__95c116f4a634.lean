-- Prove2me | Theorems.hex_38.hex_ad.Thm_P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_g_cast__95c116f4a634
-- name    : P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_g_cast__95c116f4a634
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:49:03.983863+00:00
-- url     : https://prove2.me/theorems/38adb3e2-18c2-5a00-a6a0-5092513c0113
-- title:
--   P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas g cast  95c116f4a634: P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas g cast  95c116f4a634
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas g cast  95c116f4a634 construction uses the P2 M Formalism Fourier Decay Alt P Lift Degree Lemmas g cast  95c116f4a634 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftLocalBuiltPlaces.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LiftLocalBuiltPlaces.lean#L22-L23

import Definitions.hex_0e.hex_47.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ProdOfFnMap
import Definitions.hex_13.hex_88.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LiftLocalBuiltPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LiftDegreeLemmas
open Formalism.FourierDecayAlt Formalism.QuantumDeterminants NumberField Formalism.FourierDecayAlt.P.PBL
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)] [∀ x, FiniteDimensional ℂ (Wp x)] [∀ x, FiniteDimensional ℂ (Wq x)]

theorem P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_g_cast__95c116f4a634 (S : C.HidaSetting E Wp Wq) : ((S.g : ℕ) : ℝ) = S.G.g := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LiftDegreeLemmas».«g_cast'» := P2M_Formalism_FourierDecayAlt_P_LiftDegreeLemmas_g_cast__95c116f4a634
