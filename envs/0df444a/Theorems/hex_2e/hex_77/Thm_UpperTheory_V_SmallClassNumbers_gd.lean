-- Prove2me | Theorems.hex_2e.hex_77.Thm_UpperTheory_V_SmallClassNumbers_gd
-- name    : UpperTheory.V.SmallClassNumbers.gd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:17.58718+00:00
-- url     : https://prove2.me/theorems/2e77b50e-3a38-5c9d-9007-bdf58d41c467
-- title:
--   Small Class Numbers: gd
-- statement:
--   The Small Class Numbers construction uses the gd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SmallClassNumbers/ClassNumberThree.lean#L64-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/SmallClassNumbers/ClassNumberThree.lean#L64-L86

import Definitions.hex_62.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_UnitaryThreeGroups_KatoUse
import Definitions.hex_ea.hex_07.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_SplittingFieldIsoQuadratic
import Definitions.hex_b3.hex_d4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_KstarRam
import Definitions.hex_f6.hex_67.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_PlacesQ
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_2c.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_SmallClassNumbers_ClassNumberThree
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.V.HV
open UpperTheory UpperTheory.V UpperTheory.V.SmallClassNumbers

theorem UpperTheory.V.SmallClassNumbers.gd (Ω : Type) [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] [Algebra (Kstar 3) Ω] (l : ℕ) [hl : Fact l.Prime] (e : ℕ)
    (he : 1 ≤ e) (hev : Even e) (h5 : 5 ≤ l) (hg : ¬ l - 1 ∣ 2 * e) {O : Type} [CommRing O] :
    GD Ω (Kstar 3) l e (1 : DirichletCharacter O 2) := by sorry
