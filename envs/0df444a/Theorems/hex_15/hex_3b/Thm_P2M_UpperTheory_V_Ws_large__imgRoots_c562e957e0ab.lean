-- Prove2me | Theorems.hex_15.hex_3b.Thm_P2M_UpperTheory_V_Ws_large__imgRoots_c562e957e0ab
-- name    : P2M_UpperTheory_V_Ws_large__imgRoots_c562e957e0ab
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T12:23:13.63093+00:00
-- url     : https://prove2.me/theorems/153b5aad-8c3b-5ff7-bc06-aa0d222bc8c3
-- title:
--   P2 M Upper Theory V Ws large  img Roots c562e957e0ab: P2 M Upper Theory V Ws large  img Roots c562e957e0ab
-- statement:
--   The P2 M Upper Theory V Ws large  img Roots c562e957e0ab construction uses the P2 M Upper Theory V Ws large  img Roots c562e957e0ab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/DirichletGroupPowers/ImgRoots.lean#L12-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/WeakShimuraTheory/DirichletGroupPowers/ImgRoots.lean#L12-L41

import Definitions.hex_6b.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_NearSplit
import Definitions.hex_82.hex_09.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsFacts
import Definitions.hex_a7.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_ClsOnto
import Definitions.hex_86.hex_64.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CharacterLevelBounds_RootVal
import Definitions.hex_43.hex_39.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_BchiFacts
import Definitions.hex_bd.hex_6a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostOdd
import Definitions.hex_ec.hex_7a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompIne
import Definitions.hex_52.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ExistsStrictHenselianAbsolutelyClosedLocalRing
import Definitions.hex_b6.hex_88.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_WeakShimuraTheory_DirichletGroupPowers_ImgRoots
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal IsLocalRing Polynomial UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement UpperTheory.V.Ws

theorem P2M_UpperTheory_V_Ws_large__imgRoots_c562e957e0ab :
    ∀ {O : Type} [CommRing O] [IsDomain O] (N : ℕ) [NeZero N] (χ : DirichletCharacter O N) (x : Oˣ), x ^ orderOf χ = 1 → ∃ b : (ZMod N)ˣ, χ.toUnitHom b = x := by sorry

alias «UpperTheory».«V».«Ws».«large₂».«imgRoots» := P2M_UpperTheory_V_Ws_large__imgRoots_c562e957e0ab
