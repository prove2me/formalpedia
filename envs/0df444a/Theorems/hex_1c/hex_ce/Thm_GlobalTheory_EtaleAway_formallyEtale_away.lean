-- Prove2me | Theorems.hex_1c.hex_ce.Thm_GlobalTheory_EtaleAway_formallyEtale_away
-- name    : GlobalTheory.EtaleAway.formallyEtale_away
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T12:08:28.474808+00:00
-- url     : https://prove2.me/theorems/1ccec6aa-296b-41fa-8631-ec4fd2fca3c3
-- title:
--   Etale Away: formally Etale away
-- statement:
--   The Etale Away construction uses the formally Etale away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormallyEtaleAwayOfEtaleOffMaximalIdeal.lean#L42-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormallyEtaleAwayOfEtaleOffMaximalIdeal.lean#L42-L73

import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_b2.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyEtaleAwayOfEtaleOffMaximalIdeal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing TensorProduct
open GlobalTheory GlobalTheory.EtaleAway

theorem GlobalTheory.EtaleAway.formallyEtale_away : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R]
    (A : Type) [CommRing A] [Algebra R A] [Module.Finite R A],
    (∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R →
      Algebra.Etale (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) A)) →
    ∀ g ∈ maximalIdeal R, Algebra.FormallyEtale (Localization.Away g)
      (TensorProduct R (Localization.Away g) A) := by sorry
