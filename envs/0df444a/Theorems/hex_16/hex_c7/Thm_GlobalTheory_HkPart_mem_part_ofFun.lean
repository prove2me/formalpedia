-- Prove2me | Theorems.hex_16.hex_c7.Thm_GlobalTheory_HkPart_mem_part_ofFun
-- name    : GlobalTheory.HkPart.mem_part_ofFun
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T20:37:09.107526+00:00
-- url     : https://prove2.me/theorems/16c7b66a-ea7a-50fd-a2e6-9f7c1e96fe86
-- title:
--   Hk Part: mem part of Fun
-- statement:
--   The Hk Part construction uses the mem part of Fun property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FinrankPartTrivialMulRel.lean#L102-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/FinrankPartTrivialMulRel.lean#L102-L104

import Mathlib
import Definitions.hex_22.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocallyCompactSpaceOfIsClosed
import Definitions.hex_c6.hex_60.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_FinrankPartTrivialMulRel
import Theorems.hex_d8.hex_4a.Thm_Formalism_FrobeniusOrbits_Cond_fix

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.Mt.Adelic
open GlobalTheory GlobalTheory.HkPart
variable {E G V M M' M'' : Type} [Field E] [Group G] [AddCommGroup V] [Module E V]
  [AddCommGroup M] [Module E M] [AddCommGroup M'] [Module E M'] [AddCommGroup M''] [Module E M'']
variable {π : Representation E G V} {K : Subgroup G} {R : HeckeRel E K M}

theorem GlobalTheory.HkPart.mem_part_ofFun {t : ∀ {n : ℕ} (z : Fin n → G), IsHeckeFam K z → Module.End E M} {φ : fix π K →ₗ[E] M} :
    φ ∈ part π K (HeckeRel.ofFun t) ↔ ∀ ⦃n : ℕ⦄ (z : Fin n → G) (hz : IsHeckeFam K z), φ ∘ₗ op π hz = t z hz ∘ₗ φ := by sorry
