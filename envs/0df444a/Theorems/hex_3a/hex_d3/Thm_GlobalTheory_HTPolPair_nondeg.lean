-- Prove2me | Theorems.hex_3a.hex_d3.Thm_GlobalTheory_HTPolPair_nondeg
-- name    : GlobalTheory.HTPolPair.nondeg
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T23:34:00.634972+00:00
-- url     : https://prove2.me/theorems/3ad3cbdd-0e5e-5610-9be0-88e8eb2b236b
-- title:
--   HTPol Pair: nondeg
-- statement:
--   The HTPol Pair construction uses the nondeg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorPolarisationPairingNondegenerate.lean#L21-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HarrisTaylorPolarisationPairingNondegenerate.lean#L21-L70

import Mathlib
import Definitions.hex_56.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CrysActApply
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_74.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianVarietyExistsDualPair
import Definitions.hex_05.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructure
import Definitions.hex_7c.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRelativeDimensionAbelianVarietyField
import Definitions.hex_17.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHomOfTrivStatement
import Definitions.hex_2c.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareBundleIsoSwapTrivialOfKernelPointStatement
import Definitions.hex_b7.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeExistsCompEqNsmulOfKernelKilledStatement
import Definitions.hex_f7.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarrisTaylorPolarisationPairingNondegenerate
import Theorems.hex_e9.hex_46.Thm_Formalism_L2_Pj_FundamentalDomainD5_nondeg
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HTPolPair
open GlobalTheory.AbDual

theorem GlobalTheory.HTPolPair.nondeg : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R] (b : GlobalTheory.UPel.HT.Base D R) (N : ℕ), 3 ≤ N → N.Coprime p → ∀ (k : Type) [Field k] [IsAlgClosed k] (t : Sp k ⟶ Sp R) (o₀ : GlobalTheory.UPel.HT.Obj b N t) (β : R →+* k), t = spMap β → ∀ φ : LinearMap.BilinForm k (HdR o₀.A), GlobalTheory.AbDual.IsCorrForm (dp0 k) (𝟙 _) o₀.A o₀.A o₀.P φ → ∀ x, (∀ y, φ x y = 0) → x = 0 := by sorry
