-- Prove2me | Theorems.hex_02.hex_a8.Thm_GlobalTheory_Ord2_GwIneq_Arch_isUnit_two
-- name    : GlobalTheory.Ord2.GwIneq.Arch.isUnit_two
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T14:53:18.72897+00:00
-- url     : https://prove2.me/theorems/02a873c8-dc1e-5746-a84d-7f09e80894b0
-- title:
--   Arch: is Unit two
-- statement:
--   The Arch construction uses the is Unit two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ArchimedeanInvariantsCard.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ArchimedeanInvariantsCard.lean#L10-L19

import Mathlib
import Definitions.hex_33.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ContinuousMatQApply
import Definitions.hex_59.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SelNZero
import Definitions.hex_ed.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsUnitOfForallMaximal
import Definitions.hex_4e.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ArchimedeanInvariantsCard
import Theorems.hex_2f.hex_f5.Thm_GlobalTheory_Mem_DetClass_isUnit_two

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq
open scoped Matrix
open GlobalTheory GlobalTheory.Ord2 GlobalTheory.Ord2.GwIneq GlobalTheory.Ord2.GwIneq.Arch

theorem GlobalTheory.Ord2.GwIneq.Arch.isUnit_two (l : ℕ) [Fact l.Prime] (hl : l ≠ 2) (c : Coef l) (n : ℕ) : IsUnit (2 : Qn c n) := by sorry
