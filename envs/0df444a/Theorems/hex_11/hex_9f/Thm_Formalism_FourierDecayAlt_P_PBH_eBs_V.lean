-- Prove2me | Theorems.hex_11.hex_9f.Thm_Formalism_FourierDecayAlt_P_PBH_eBs_V
-- name    : Formalism.FourierDecayAlt.P.PBH.eBs_V
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T22:13:36.328225+00:00
-- url     : https://prove2.me/theorems/119f27fe-e241-5182-9215-4d1b292b9c6b
-- title:
--   PBH: e Bs V
-- statement:
--   The PBH construction uses the e Bs V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearFormRadicalRankOne.lean#L24-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/HermitianCurvature/HermitianCurvatureProofs/LinearFormRadicalRankOne.lean#L24-L29

import Definitions.hex_eb.hex_5a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RadicalUnipotentFirstBasisEqOne
import Definitions.hex_fd.hex_54.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LinearFormRadicalRankOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Formalism.QuantumDeterminants Formalism.FourierDecayAlt
open scoped ComplexConjugate
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBH
variable {k : ℕ}

theorem Formalism.FourierDecayAlt.P.PBH.eBs_V {n ρ' : ℕ} (p : Fin (2 * (n + ρ') + k + 1)) (hp : n ≤ p.val) (hp' : p.val < n + (2 * ρ' + k + 1)) :
    (U.eB k n ρ').symm p = Sum.inl (Sum.inr ⟨p.val - n, by omega⟩) := by sorry
