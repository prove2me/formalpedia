-- Prove2me | Theorems.hex_00.hex_0d.Thm_GlobalTheory_FormTorsion_rel_prod
-- name    : GlobalTheory.FormTorsion.rel_prod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:32:06.971819+00:00
-- url     : https://prove2.me/theorems/000d13be-26a4-5640-9eec-24dc14d11d71
-- title:
--   Form Torsion: rel prod
-- statement:
--   The Form Torsion construction uses the rel prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/WeilPairingTorsionBasisSymplectic.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/WeilPairingTorsionBasisSymplectic.lean#L18-L28

import Mathlib
import Definitions.hex_f7.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilPairingOfPolarisationFormLinCombStatement
import Definitions.hex_90.hex_42.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_WeilIsAlternatingSkewNatural
import Definitions.hex_26.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNeZeroHalfStandardAltFormConstOfExponentOn
import Definitions.hex_b9.hex_40.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_SectionsHaveFiniteDimension
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_71.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelProdPow
import Definitions.hex_64.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilPairingTorsionBasisSymplectic
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZV
open GlobalTheory GlobalTheory.FormTorsion

theorem GlobalTheory.FormTorsion.rel_prod {G U : Type} [Monoid G] [CommMonoid U] (R : G → U → Prop) (h1 : R 1 1)
    (hm : ∀ x x' c c', R x c → R x' c' → R (x * x') (c * c')) :
    ∀ (n : ℕ) (y : Fin n → G) (c : Fin n → U) (a : Fin n → ℕ), (∀ i, R (y i) (c i)) →
      R (List.ofFn fun i => y i ^ a i).prod (∏ i, c i ^ a i) := by sorry
