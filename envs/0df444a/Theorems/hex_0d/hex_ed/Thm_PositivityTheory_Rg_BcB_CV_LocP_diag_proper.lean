-- Prove2me | Theorems.hex_0d.hex_ed.Thm_PositivityTheory_Rg_BcB_CV_LocP_diag_proper
-- name    : PositivityTheory.Rg.BcB.CV.LocP.diag_proper
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:32:03.139177+00:00
-- url     : https://prove2.me/theorems/0ded4c5c-eb2a-58c0-85fa-26a3f6096f18
-- title:
--   Loc P: diag proper
-- statement:
--   The Loc P construction uses the diag proper property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/QuotientVanishing/LocalQuotientIntegrals/IsCompactEntryBall.lean#L88-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/QuotientVanishing/LocalQuotientIntegrals/IsCompactEntryBall.lean#L88-L152

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_64.hex_28.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedCentralizerIsNormOneTorus
import Definitions.hex_17.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOneMulCompactOfTwistedNormCompact
import Definitions.hex_87.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousConjNilSymm
import Definitions.hex_fc.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwCentPreservesFlag
import Definitions.hex_df.hex_b4.Def_Formalism_WachLatticeTwists_RamifiedBlockRings_RamifiedBlockProofs_DensityPointOfCornerSimple
import Definitions.hex_0e.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_LocalQuotientIntegrals_IsCompactEntryBall
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial PositivityTheory.Rg.BcB PositivityTheory.Rg.Tf.Loc
open scoped Pointwise
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CV PositivityTheory.Rg.BcB.CV.LocP
variable {n : ℕ}

theorem PositivityTheory.Rg.BcB.CV.LocP.diag_proper (lam : Fin n → ℂ) (hl : Function.Injective lam)
    (C : Set (Matrix (Fin n) (Fin n) ℂ)) (hC : IsCompact C) :
    ∃ K : Set (GL (Fin n) ℂ), IsCompact K ∧ ∀ y : GL (Fin n) ℂ,
      (y⁻¹).val * diagonal lam * y.val ∈ C →
      ∃ (t k : GL (Fin n) ℂ) (s : Fin n → ℂ), k ∈ K ∧ y = t * k ∧ t.val = diagonal s := by sorry
