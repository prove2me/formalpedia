-- Prove2me | Theorems.hex_05.hex_86.Thm_UpperTheory_V_HV_omT
-- name    : UpperTheory.V.HV.omT
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:15:28.370465+00:00
-- url     : https://prove2.me/theorems/0586ae4e-36d6-5ccb-90b7-c412f47c88d6
-- title:
--   HV: om T
-- statement:
--   The HV construction uses the om T property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/ExistsStrictHenselianAbsolutelyClosedLocalRing.lean#L98-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/ExistsStrictHenselianAbsolutelyClosedLocalRing.lean#L98-L160

import Definitions.hex_6a.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_EtaKer
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_0f.hex_ec.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_DvrFacts
import Definitions.hex_30.hex_11.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_GaloisCohomologyLength_LevelLeIne
import Definitions.hex_cb.hex_5e.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_TotallyRealRoots_EqOneOfMemPrincOne
import Definitions.hex_52.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ExistsStrictHenselianAbsolutelyClosedLocalRing
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.omT :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (l : ℕ) [Fact l.Prime] (c : Coef l), (∃! w : G ℚ Ω →* c.Oˣ, IsOmT c w) ∧ ∀ w : G ℚ Ω →* c.Oˣ, IsOmT c w →
      w.ker = (cycMod ℚ Ω l 1).ker ∧ w.ker = (Chr.cls ℚ Ω l).ker ∧ orderOf w = l - 1 ∧ IsOpen (w.ker : Set (G ℚ Ω)) ∧
      (∀ σ : G ℚ Ω, IsCC σ → l ≠ 2 → w σ = -1) ∧
      (∀ A : ValuationSubring Ω, ¬ A.valuation (l : Ω) < 1 → Ine (F := ℚ) A ≤ w.ker) ∧
      (∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → ∀ j : ℕ, Ine (F := ℚ) A ≤ (w ^ j).ker → l - 1 ∣ j) ∧
      ∀ θ : G ℚ Ω →* c.Oˣ, w.ker ≤ θ.ker → ∃ b < l - 1, θ = w ^ b := by sorry
