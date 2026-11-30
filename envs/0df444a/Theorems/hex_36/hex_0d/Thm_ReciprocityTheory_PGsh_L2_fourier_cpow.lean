-- Prove2me | Theorems.hex_36.hex_0d.Thm_ReciprocityTheory_PGsh_L2_fourier_cpow
-- name    : ReciprocityTheory.PGsh.L2.fourier_cpow
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-25T11:05:52.336+00:00
-- url     : https://prove2.me/theorems/360de237-9533-466d-8de8-0833d7384775
-- title:
--   L2: fourier cpow
-- statement:
--   The L2 construction uses the fourier cpow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/ValuationFourierLeOne.lean#L99-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/ReciprocityTheory/DualLattices/ValuationFourierLeOne.lean#L99-L105

import Definitions.hex_32.hex_33.Def_ReciprocityTheory_DualLattices_ValuationDetEqOfSpanEq
import Definitions.hex_a3.hex_21.Def_ReciprocityTheory_DualLattices_ValuationFourierLeOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.PGsh ReciprocityTheory.PGsh.L2
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
variable {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]

theorem ReciprocityTheory.PGsh.L2.fourier_cpow {H : Type} (χ : H → AddChar N C) (u : N → C) (h : H) :
    ∀ k, fourier (R := R) (fun h a => χ h a) (cpow u k) h =
      fourier (R := R) (fun h a => χ h a) u h ^ k
  := by sorry
