-- Prove2me | Theorems.hex_2d.hex_41.Thm_UpperTheory_V_Z_Kato_WeilSphericalRecords_locQ
-- name    : UpperTheory.V.Z.Kato.WeilSphericalRecords.locQ
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-19T02:50:31.850359+00:00
-- url     : https://prove2.me/theorems/2d410fea-6954-5536-b87e-8f80a7e02f18
-- title:
--   Weil Spherical Records: loc Q
-- statement:
--   The Weil Spherical Records construction uses the loc Q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/SphericalDecomposition/IsFrobOfRs.lean#L71-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/KatoQuadraticCharacters/SphericalDecomposition/IsFrobOfRs.lean#L71-L91

import Definitions.hex_1d.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SphericalDecomposition_SphOfWit
import Definitions.hex_61.hex_f3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_SphericalDecomposition_IsFrobOfRs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.GalOfCusp
open UpperTheory.V UpperTheory.V.Af UpperTheory.V.Z.Win UpperTheory.V.Z.Kato UpperTheory.V.Z.Kato.WeilSphericalRecords UpperTheory.Zero.LLC
open scoped Pointwise

theorem UpperTheory.V.Z.Kato.WeilSphericalRecords.locQ :
    PlainRec → PlainOf → RecTExists → BcSplit → PotOf → LocK → LocQ := by sorry
