-- Prove2me | Theorems.hex_46.hex_3f.Thm_GlobalTheory_IntegralFamTriple_exists_triple
-- name    : GlobalTheory.IntegralFamTriple.exists_triple
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T23:19:42.370389+00:00
-- url     : https://prove2.me/theorems/463f8d6e-8a33-5748-89e0-79972f2e89cd
-- title:
--   Integral Fam Triple: exists triple
-- statement:
--   The Integral Fam Triple construction uses the exists triple property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralSectionsThetaShiftTriple.lean#L93-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIntegralSectionsThetaShiftTriple.lean#L93-L116

import Mathlib
import Definitions.hex_b6.hex_da.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasDefect
import Definitions.hex_43.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidChart
import Definitions.hex_12.hex_d1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ToroidalCompactificationBis_b38c45fba9756034
import Definitions.hex_de.hex_88.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFamOfReps
import Definitions.hex_e8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DimEqOfFiniteSurjective
import Definitions.hex_0d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsClearDenominatorBundleSectionGenericFibreStatement
import Definitions.hex_39.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitValueTranslatedBundleSectionStatement
import Definitions.hex_19.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegralSectionsThetaShiftTriple
import Theorems.hex_83.hex_e4.Thm_GlobalTheory_AbLaw_CechOne_exists_triple
import Theorems.hex_05.hex_56.Thm_GlobalTheory_PeriodPoint_exists_triple
import Theorems.hex_11.hex_ec.Thm_GlobalTheory_TripleOut_exists_triple
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj Matrix TensorProduct
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open ReciprocityTheory.ChartRestriction.G.PullbackSections (TanM tv)
open GlobalTheory.KS (rsT pbT C1 IsCoc IsCob)
open GlobalTheory.LogKS (IsField)
open GlobalTheory.RayEv (Ray)
open GlobalTheory.Toroidal GlobalTheory.LogKS GlobalTheory.LogKSChart GlobalTheory.Heat
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.IntegralFamTriple
variable {R : Type} [CommRing R] [IsDomain R]

theorem GlobalTheory.IntegralFamTriple.exists_triple : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [IsNoetherianRing R] [IsAdicComplete (maximalIdeal R) R] (Dd : DegData R (maximalIdeal R)) (k : ℕ), 1 ≤ k → ∀ (mu mu' α : Dd.toPre.X), ∃ (σ : Dd.toPre.SecB k α) (σ₁ : Dd.toPre.SecB k (α + k • mu)) (σ₂ : Dd.toPre.SecB k (α + k • mu + k • mu')) (e : Dd.toPre.SecB k (α + k • mu + k • mu') = Dd.toPre.SecB k (α + k • (mu + mu'))), ShiftEq Dd.toPre k mu α σ σ₁ 0 σ₁ ∧ ShiftEq Dd.toPre k mu' (α + k • mu) σ₁ σ₂ 0 σ₂ ∧ ShiftEq Dd.toPre k (mu + mu') α σ (cast e σ₂) 0 (cast e σ₂) ∧ ∃ (z : (DegPre.BF Dd.toPre (FractionRing R)).left) (J : ((DegPre.BF Dd.toPre (FractionRing R)).left ⟶ Dd.toPre.P.A.left) → Dd.toPre.P.L.ι), Good Dd.toPre.P.L z J ∧ IsUnit (sval σ (DegPre.trF Dd.toPre (FractionRing R) (mu + mu') ≫ DegPre.prB Dd.toPre (FractionRing R)).left z J) := by sorry
