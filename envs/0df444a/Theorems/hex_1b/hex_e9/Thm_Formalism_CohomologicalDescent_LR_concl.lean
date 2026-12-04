-- Prove2me | Theorems.hex_1b.hex_e9.Thm_Formalism_CohomologicalDescent_LR_concl
-- name    : Formalism.CohomologicalDescent.LR.concl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T21:47:10.869672+00:00
-- url     : https://prove2.me/theorems/1be995fa-5ad9-553d-8051-a6190eb68b76
-- title:
--   LR: concl
-- statement:
--   The LR construction uses the concl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LriEVPowCoe.lean#L103-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PieriBlockIdeals/PieriColumnMinors/LriEVPowCoe.lean#L103-L121

import Definitions.hex_2f.hex_d1.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_XiOfDepth2
import Definitions.hex_25.hex_3c.Def_Formalism_PieriBlockIdeals_PieriColumnMinors_LriEVPowCoe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.CohomologicalDescent Formalism.CohomologicalDescent.LR
open Formalism.GradedWeylDivisibility Formalism.CohomologicalDescent.Symmetrization Formalism.CohomologicalDescent.BinaryFormsExample

theorem Formalism.CohomologicalDescent.LR.concl (l : ℕ) (hl : l.Prime) (p q w : ℕ) (lam2 : Fin q → ℕ)
    (x : MvPolynomial (Fin (p + q) × Fin (p + q)) ℤ)
    (hx' : intQ _ _ x ∈ dualWeyl ℚ (p + q) (p + q) (LD.blockWt p q w lam2)) (E : ℕ)
    (h : ((l : Zl l) ^ E) • (⟨intQ _ _ x, hx'⟩ : VQ p q w lam2) ∈
      DeltaAll (rationalBlockModuleSetting p q w lam2) (DelLR l hl p q w lam2)) :
    ∃ m : ℤ, ¬ (l : ℤ) ∣ m ∧ (m * (l : ℤ) ^ E) • x ∈ weyl ℤ (p + q) (p + q) le_rfl (LD.blockWt p q w lam2) := by sorry
