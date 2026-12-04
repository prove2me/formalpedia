-- Prove2me | Theorems.hex_00.hex_ad.Thm_Formalism_L2_GlobalTheoryTheory_LemB_psi_subP
-- name    : Formalism.L2.GlobalTheoryTheory.LemB.psi_subP
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:27:56.286868+00:00
-- url     : https://prove2.me/theorems/00adeec9-85b9-57a4-bb2d-955950a8443e
-- title:
--   Lem B: psi sub P
-- statement:
--   The Lem B construction uses the psi sub P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/PairingEqLimitPairing.lean#L82-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/CoordinateLengths/PairingEqLimitPairing.lean#L82-L104

import Definitions.hex_c3.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_IntegralTensorBasisLinIndep
import Definitions.hex_b7.hex_50.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_PairingContinuityBound
import Definitions.hex_c0.hex_67.Def_Formalism_LocalToGlobal_GlobalTheory_CoordinateLengths_PairingEqLimitPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LemB
open MvPolynomial Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ} (τ₀ : ι) (κ : ι → Type) [∀ τ, Fintype (κ τ)]
  [∀ τ, DecidableEq (κ τ)] (b : ∀ τ, κ τ → MvPolynomial (Fin N × Fin N) ℂ) (O : Subring ℂ)

theorem Formalism.L2.GlobalTheoryTheory.LemB.psi_subP (o : ι → Matrix (Fin N) (Fin N) ℂ) (ho : ∀ τ, τ ≠ τ₀ → o τ = 1)
    (h : (∀ τ : {τ // τ ≠ τ₀}, κ τ.1) → MvPolynomial (Fin N × Fin N) ℂ) :
    Formalism.L2.Forms.subP o (mvPolynomialProductExtension τ₀ κ b h) = mvPolynomialProductExtension τ₀ κ b (fun g => Formalism.GradedWeylDivisibility.rowAct ℂ (o τ₀) (h g)) := by sorry
