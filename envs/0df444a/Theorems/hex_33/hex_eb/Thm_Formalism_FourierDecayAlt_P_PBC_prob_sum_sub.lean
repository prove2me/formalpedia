-- Prove2me | Theorems.hex_33.hex_eb.Thm_Formalism_FourierDecayAlt_P_PBC_prob_sum_sub
-- name    : Formalism.FourierDecayAlt.P.PBC.prob_sum_sub
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:57:45.234862+00:00
-- url     : https://prove2.me/theorems/33eb0dd9-3932-5992-9805-f60d14833f10
-- title:
--   PBC: prob sum sub
-- statement:
--   The PBC construction uses the prob sum sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ImageProdLoc.lean#L25-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/ImageProdLoc.lean#L25-L28

import Definitions.hex_31.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_IntegrableInvCube
import Definitions.hex_cd.hex_8b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_PBBLiftV
import Definitions.hex_17.hex_c6.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ImageProdLoc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBC
open Formalism.FourierDecayAlt Finset Filter Topology MeasureTheory NumberField
open scoped ComplexConjugate ComplexOrder
noncomputable section
open Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {Wp Wq : InfinitePlace E → Type}
  [∀ x, NormedAddCommGroup (Wp x)] [∀ x, InnerProductSpace ℂ (Wp x)] [∀ x, NormedAddCommGroup (Wq x)]
  [∀ x, InnerProductSpace ℂ (Wq x)]

theorem Formalism.FourierDecayAlt.P.PBC.prob_sum_sub {W : Type} {A Wd : Finset W} {θ : W → ℝ} (hθ : TB.IsProb A θ) (h : A ⊆ Wd) :
    ∑ u ∈ Wd, θ u = 1 := by sorry
