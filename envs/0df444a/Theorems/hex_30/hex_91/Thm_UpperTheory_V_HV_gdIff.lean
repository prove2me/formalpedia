-- Prove2me | Theorems.hex_30.hex_91.Thm_UpperTheory_V_HV_gdIff
-- name    : UpperTheory.V.HV.gdIff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:38:02.073467+00:00
-- url     : https://prove2.me/theorems/3091338f-6608-5af1-b9b0-ed628b1fbe6e
-- title:
--   HV: gd Iff
-- statement:
--   The HV construction uses the gd Iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/GdIffIndex.lean#L78-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/GdIffIndex.lean#L78-L266

import Definitions.hex_6a.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_EtaKer
import Definitions.hex_52.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ExistsStrictHenselianAbsolutelyClosedLocalRing
import Definitions.hex_12.hex_4d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CongrFacts
import Definitions.hex_5f.hex_90.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PsiBar
import Definitions.hex_ec.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompIne
import Definitions.hex_bd.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PartOrd
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_ba.hex_30.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_GalEmbTop
import Definitions.hex_c7.hex_60.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_GdIffIndex
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.gdIff :
    ∀ (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] (K : Type) [Field K] [NumberField K] [Algebra K Ω] (l : ℕ) [Fact l.Prime] (c : Coef l) (e N : ℕ) [NeZero N]
      (ψ : DirichletCharacter c.O N), (GD Ω K l e ψ ↔ ∃ (w η : G ℚ Ω →* c.Oˣ) (a : ℕ), GDlit c K e ψ w η a) ∧
        ∀ (w η : G ℚ Ω →* c.Oˣ) (a : ℕ), GDlit c K e ψ w η a → Chr.dirG ℚ Ω (chiP l ψ) = Chr.dirG ℚ Ω ψ * (w ^ a)⁻¹ := by sorry
