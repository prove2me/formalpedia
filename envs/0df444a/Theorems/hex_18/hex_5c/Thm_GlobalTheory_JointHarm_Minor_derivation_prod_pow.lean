-- Prove2me | Theorems.hex_18.hex_5c.Thm_GlobalTheory_JointHarm_Minor_derivation_prod_pow
-- name    : GlobalTheory.JointHarm.Minor.derivation_prod_pow
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T08:59:59.696577+00:00
-- url     : https://prove2.me/theorems/185c5e2a-f967-458e-abbe-020b9f9b26a3
-- title:
--   Minor: derivation prod pow
-- statement:
--   The Minor construction uses the derivation prod pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivationProdPow.lean#L72-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/DerivationProdPow.lean#L72-L77

import Mathlib
import Definitions.hex_f8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ISupEigenspaceEqTop
import Definitions.hex_72.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivationProdPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial GlobalTheory.Capelli Formalism.BasicNotions.TH GlobalTheory.JointHarm
open GlobalTheory GlobalTheory.JointHarm GlobalTheory.JointHarm.Minor

theorem GlobalTheory.JointHarm.Minor.derivation_prod_pow {A ι : Type*} [CommRing A] [Algebra ℂ A]
    (D : Derivation ℂ A A) (s : Finset ι) (f : ι → A) (e : ι → ℕ) (c : ι → ℂ)
    (h : ∀ i, D (f i) = c i • f i) :
    D (∏ i ∈ s, f i ^ e i) = (∑ i ∈ s, (e i : ℂ) * c i) • ∏ i ∈ s, f i ^ e i := by sorry
