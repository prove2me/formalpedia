-- Prove2me | Theorems.hex_1d.hex_1f.Thm_UpperTheory_V_HV_compCond
-- name    : UpperTheory.V.HV.compCond
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:27:41.151931+00:00
-- url     : https://prove2.me/theorems/1d1fe9b5-9650-57fd-b8f6-2ee662099169
-- title:
--   HV: comp Cond
-- statement:
--   The HV construction uses the comp Cond property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/CompCond.lean#L74-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/CompCond.lean#L74-L99

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_ad.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ProjFacts
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompCond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.compCond :
    ∀ (O : Type) [CommRing O] [IsDomain O] (N : ℕ) [NeZero N] (χ : DirichletCharacter O N) (r : ℕ), r.Prime →
      (comp r χ).conductor = ordProj[r] χ.conductor ∧ (comp r χ = 1 ↔ ¬ r ∣ χ.conductor) ∧
      (χ * (comp r χ)⁻¹).conductor = ordCompl[r] χ.conductor ∧ 2 ^ c2 χ = (psi2 χ).conductor ∧ 2 ^ c2 χ ∣ N ∧
      ∀ (M : ℕ), M ∣ N → (χ.conductor ∣ M ↔ ∀ p ∈ N.primeFactors, (comp p χ).conductor ∣ M) := by sorry
