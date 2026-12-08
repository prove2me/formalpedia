-- Prove2me | Theorems.hex_35.hex_9e.Thm_Formalism_MainNotions_TestSideCounting_nd_OpCl
-- name    : Formalism.MainNotions.TestSideCounting.nd_OpCl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T22:17:38.765858+00:00
-- url     : https://prove2.me/theorems/359e74fd-7298-5a77-b592-aa77e3a5866b
-- title:
--   Test Side Counting: nd Op Cl
-- statement:
--   The Test Side Counting construction uses the nd Op Cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/NormDegUniv.lean#L137-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/DualFockLinear/NormDegUniv.lean#L137-L148

import Definitions.hex_79.hex_9c.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_Lemma4ElementZero
import Definitions.hex_e0.hex_d3.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_FockRLinDual
import Definitions.hex_26.hex_e9.Def_Formalism_SharpRestriction_GrowthBounds_DualFockLinear_NormDegUniv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.TestSideCounting
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14
open Formalism.L2.G.Model (Lin)
variable {R : Type} [CommRing R] {n' k : ℕ}

theorem Formalism.MainNotions.TestSideCounting.nd_OpCl (N N' : Fin n' → Matrix (Fin k) (Fin k) R) (h : ∀ s, N s * N' s = 1) (r T : ℕ) (TT : Finset (Fin n'))
    (c : ℕ) (M : Submodule R (MvPolynomial (Fin n' × Fin k) R)) (hM : ∀ f ∈ M, Lin N f ∈ NDsub R n' k r T) :
    ∀ f ∈ OpCl TT c M, Lin N f ∈ NDsub R n' k r (T + TT.card * c) := by sorry
