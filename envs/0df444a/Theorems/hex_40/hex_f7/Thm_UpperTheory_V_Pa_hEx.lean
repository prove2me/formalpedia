-- Prove2me | Theorems.hex_40.hex_f7.Thm_UpperTheory_V_Pa_hEx
-- name    : UpperTheory.V.Pa.hEx
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:35:54.647226+00:00
-- url     : https://prove2.me/theorems/40f72cbb-62cd-50ca-a166-9d281c62bf34
-- title:
--   Pa: h Ex
-- statement:
--   The Pa construction uses the h Ex property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ChebotarevFamilies/StarSingle.lean#L70-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/ChebotarevFamilies/StarSingle.lean#L70-L152

import Definitions.hex_e5.hex_32.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_TaylorWilesObstructionBound
import Definitions.hex_fa.hex_5d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_ChebotarevFamilies_StarSingle
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal IsLocalRing Filter UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa

theorem UpperTheory.V.Pa.hEx :
    ∀ (l : ℕ) [Fact l.Prime] (F : GFrame l) (O : Type) [CommRing O] [IsLocalRing O] [Algebra ℤ_[l] O] (n : ℕ) [CharP (ResidueField O) l] (r : Resid F O n), ∃ H : OpenNormalSubgroup F.Γ, ∀ g : F.Γ, g ∈ H ↔ ∃ h : F.η g = 1, (∀ i, r.chib i ⟨g, h⟩ = 1) ∧ PadicInt.toZMod ((F.ε g : ℤ_[l]ˣ) : ℤ_[l]) = 1 := by sorry
