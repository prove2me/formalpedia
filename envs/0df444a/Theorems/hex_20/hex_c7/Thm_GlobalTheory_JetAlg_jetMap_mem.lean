-- Prove2me | Theorems.hex_20.hex_c7.Thm_GlobalTheory_JetAlg_jetMap_mem
-- name    : GlobalTheory.JetAlg.jetMap_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:57:30.418087+00:00
-- url     : https://prove2.me/theorems/20c72f16-7015-55e0-afe8-232887877527
-- title:
--   Jet Alg: jet Map mem
-- statement:
--   The Jet Alg construction uses the jet Map mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JetOperatorBideterminantBasisReprIsAlgebraic.lean#L85-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JetOperatorBideterminantBasisReprIsAlgebraic.lean#L85-L90

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_ed.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetOperatorBideterminantBasisReprIsAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.JetAlg
open Formalism.L2.DIV Formalism.BasicNotions
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem GlobalTheory.JetAlg.jetMap_mem (J : (DVar ι a b →₀ ℕ) → ℂ) (hJ : ∀ m, IsAlgebraic ℚ (J m)) (nn : ι → ℕ)
    {P : Pol ℂ ι a} (hP : P ∈ algPol (ι × Fin a × Fin a)) :
    jetMap J nn P ∈ algPol (ι × Fin b × Fin b) := by sorry
