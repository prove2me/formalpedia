-- Prove2me | Theorems.hex_3f.hex_9f.Thm_UpperTheory_Lit_Bur_sylvester_inertia_signForm_congr_splitHermitian
-- name    : UpperTheory.Lit.Bur.sylvester_inertia_signForm_congr_splitHermitian
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:19:55.140338+00:00
-- url     : https://prove2.me/theorems/3f9f3602-3086-54e4-8b0e-6deed7e5f4fe
-- title:
--   Bur: sylvester inertia sign Form congr split Hermitian
-- statement:
--   The Bur construction uses the sylvester inertia sign Form congr split Hermitian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SylvesterInertiaSignFormCongrSplitHermitian.lean#L22-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/BesselModels/SylvesterInertiaSignFormCongrSplitHermitian.lean#L22-L23

import Mathlib
import Definitions.hex_1c.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BesselFrameTranslatedPerpOfIsFrame
import Definitions.hex_5c.hex_4b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_TransportIntA
import Definitions.hex_d6.hex_99.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_BesselModels_SylvesterInertiaSignFormCongrSplitHermitian
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
open Matrix GlobalTheory.RealBessel GlobalTheory.BesselMapOne Formalism.L2.Theta GlobalTheory.SmVec
set_option maxHeartbeats 1000000

theorem UpperTheory.Lit.Bur.sylvester_inertia_signForm_congr_splitHermitian : ∀ {m r : ℕ} (ε : Fin (2 * r + m + 1) → Bool) {Q Qi : Matrix (Fin (2 * r + m + 1)) (Fin (2 * r + m + 1)) ℂ} (h1 : Q * Qi = 1) (h2 : Qi * Q = 1) (hg : Qᴴ * Formalism.REAL.Jm ε * Q = Formalism.QuantumDeterminants.Hpk m r), (Finset.univ.filter fun i => ε i = true).card = m + r := by sorry
