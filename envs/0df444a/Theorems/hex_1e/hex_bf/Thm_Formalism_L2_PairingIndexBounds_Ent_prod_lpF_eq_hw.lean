-- Prove2me | Theorems.hex_1e.hex_bf.Thm_Formalism_L2_PairingIndexBounds_Ent_prod_lpF_eq_hw
-- name    : Formalism.L2.PairingIndexBounds.Ent.prod_lpF_eq_hw
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T15:27:44.048918+00:00
-- url     : https://prove2.me/theorems/1ebf2198-b0fb-4820-a8ff-d37e447e0103
-- title:
--   Ent: prod lp F eq hw
-- statement:
--   The Ent construction uses the prod lp F eq hw property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L421-L427
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L421-L427

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
variable {R : Type} [CommRing R] {n : ℕ}

theorem Formalism.L2.PairingIndexBounds.Ent.prod_lpF_eq_hw (ν : Fin n → ℕ) (c : ℕ) (g : Fin c → ℕ) (hg : ∀ k, g k ≤ n)
    (hcount : ∀ s : Fin n, (Finset.univ.filter fun k : Fin c => g k = s.val + 1).card = ν s - nuNext ν s) :
    ∏ k : Fin c, lpF R n (g k) = hw R le_rfl ν := by sorry
