-- Prove2me | Theorems.hex_0a.hex_a8.Thm_GlobalTheory_DedekindCodim_exists_sub_mem
-- name    : GlobalTheory.DedekindCodim.exists_sub_mem
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T11:38:04.862978+00:00
-- url     : https://prove2.me/theorems/0aa87d5d-83fd-58fc-a21a-e5bc9b6d8ae4
-- title:
--   Dedekind Codim: exists sub mem
-- statement:
--   The Dedekind Codim construction uses the exists sub mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DedekindFiniteTypeIdealCodimension.lean#L30-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/DedekindFiniteTypeIdealCodimension.lean#L30-L36

import Mathlib
import Definitions.hex_83.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DedekindFiniteTypeIdealCodimension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
open GlobalTheory
open GlobalTheory.DedekindCodim
variable {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDedekindDomain A] [Algebra k A]
  [Algebra.FiniteType k A]

theorem GlobalTheory.DedekindCodim.exists_sub_mem (P : Ideal A) [P.IsMaximal] (a : A) :
    ∃ c : k, a - algebraMap k A c ∈ P := by sorry
