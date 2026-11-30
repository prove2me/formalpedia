-- Prove2me | Theorems.hex_40.hex_9c.Thm_GlobalTheory_FracAlgEtale_exists_isAlgebraic_ratFunc_residue
-- name    : GlobalTheory.FracAlgEtale.exists_isAlgebraic_ratFunc_residue
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:17:46.734812+00:00
-- url     : https://prove2.me/theorems/409c0308-0540-42f7-ac01-4a349f7f070d
-- title:
--   Frac Alg Etale: exists is Algebraic rat Func residue
-- statement:
--   The Frac Alg Etale construction uses the exists is Algebraic rat Func residue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleMaximalQuotientAlgebraic.lean#L86-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleMaximalQuotientAlgebraic.lean#L86-L94

import Mathlib
import Definitions.hex_aa.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsAlgebraicRatFuncFractionRingDedekind
import Definitions.hex_76.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleMaximalQuotientAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
open GlobalTheory.FracAlgEtale

theorem GlobalTheory.FracAlgEtale.exists_isAlgebraic_ratFunc_residue : ∀ (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDedekindDomain B] [Algebra k B] [Algebra.FiniteType k B], ¬ IsField B → ∀ (f : B), f ≠ 0 → ∀ (A' : Type) [CommRing A'] [Algebra B A'] [Algebra.Etale B A'] (M : MaximalSpectrum (FractionRing (Localization.Away (algebraMap B A' f)))), ∃ _ : Algebra (RatFunc k) (FractionRing (Localization.Away (algebraMap B A' f)) ⧸ M.asIdeal), Algebra.IsAlgebraic (RatFunc k) (FractionRing (Localization.Away (algebraMap B A' f)) ⧸ M.asIdeal) := by sorry
