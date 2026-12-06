-- Prove2me | Theorems.hex_3a.hex_96.Thm_P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_eI_X__35b1ce54f257
-- name    : P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_eI_X__35b1ce54f257
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T11:47:48.533405+00:00
-- url     : https://prove2.me/theorems/3a9650e5-94d6-5d77-9af1-d7d8ba06dbb7
-- title:
--   P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas e I X  35b1ce54f257: P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas e I X  35b1ce54f257
-- statement:
--   The P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas e I X  35b1ce54f257 construction uses the P2 M Formalism Fourier Decay Alt P Left Fubini Lemmas e I X  35b1ce54f257 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerBlockActionInvariant.lean#L66-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/CornerBlockActionInvariant.lean#L66-L70

import Definitions.hex_7b.hex_18.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_EmbeddedGroupMeasurePreserving
import Definitions.hex_30.hex_ea.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SigmaFiniteOfHaar
import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
import Definitions.hex_b4.hex_7e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjugateBlockSingleLastColumn
import Definitions.hex_f6.hex_ec.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CornerBlockActionInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.LeftFubiniLemmas
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants
variable {k p ρ : ℕ}

theorem P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_eI_X__35b1ce54f257 (a : ℕ) (ha : a < p) (h : a < p + ρ) :
    eI k (p + ρ) ⟨a, h⟩ = U.eB k p ρ (Sum.inl (Sum.inl ⟨a, ha⟩)) := by sorry

alias «Formalism».«FourierDecayAlt».«P».«LeftFubiniLemmas».«eI_X'» := P2M_Formalism_FourierDecayAlt_P_LeftFubiniLemmas_eI_X__35b1ce54f257
