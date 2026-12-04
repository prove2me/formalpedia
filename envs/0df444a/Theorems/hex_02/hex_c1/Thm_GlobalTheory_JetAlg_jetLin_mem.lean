-- Prove2me | Theorems.hex_02.hex_c1.Thm_GlobalTheory_JetAlg_jetLin_mem
-- name    : GlobalTheory.JetAlg.jetLin_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:57:10.102282+00:00
-- url     : https://prove2.me/theorems/02c16dd9-ad62-588e-a522-cdd85a497157
-- title:
--   Jet Alg: jet Lin mem
-- statement:
--   The Jet Alg construction uses the jet Lin mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JetOperatorBideterminantBasisReprIsAlgebraic.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/JetOperatorBideterminantBasisReprIsAlgebraic.lean#L77-L83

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

theorem GlobalTheory.JetAlg.jetLin_mem (J : (DVar ι a b →₀ ℕ) → ℂ) (hJ : ∀ m, IsAlgebraic ℚ (J m))
    {p : MvPolynomial ((ι × Fin b × Fin b) ⊕ DVar ι a b) ℂ} (hp : p ∈ algPol _) :
    jetLin J p ∈ algPol (ι × Fin b × Fin b) := by sorry
