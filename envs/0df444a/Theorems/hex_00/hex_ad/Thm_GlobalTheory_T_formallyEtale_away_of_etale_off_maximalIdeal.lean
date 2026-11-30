-- Prove2me | Theorems.hex_00.hex_ad.Thm_GlobalTheory_T_formallyEtale_away_of_etale_off_maximalIdeal
-- name    : GlobalTheory.T.formallyEtale_away_of_etale_off_maximalIdeal
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:32:42.205419+00:00
-- url     : https://prove2.me/theorems/00ad93c8-d184-4c32-8271-2c2f23c7e897
-- title:
--   T: formally Etale away of etale off maximal Ideal
-- statement:
--   The T construction uses the formally Etale away of etale off maximal Ideal property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormallyEtaleAwayOfEtaleOffMaximalIdealStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FormallyEtaleAwayOfEtaleOffMaximalIdealStatement.lean#L7-L8

import Mathlib
import Definitions.hex_b2.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyEtaleAwayOfEtaleOffMaximalIdeal
import Mathlib
import Definitions.hex_e0.hex_9b.Def_ReciprocityTheory_CommutativeAlgebra_CohenMacaulay_ModDepthGE
import Definitions.hex_61.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FormallyEtaleAwayOfEtaleOffMaximalIdealStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.formallyEtale_away_of_etale_off_maximalIdeal : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] (A : Type) [CommRing A] [Algebra R A] [Module.Finite R A], (∀ (p : Ideal R) [p.IsPrime], p ≠ maximalIdeal R → Algebra.Etale (Localization.AtPrime p) (TensorProduct R (Localization.AtPrime p) A)) → ∀ g ∈ maximalIdeal R, Algebra.FormallyEtale (Localization.Away g) (TensorProduct R (Localization.Away g) A) := by sorry
