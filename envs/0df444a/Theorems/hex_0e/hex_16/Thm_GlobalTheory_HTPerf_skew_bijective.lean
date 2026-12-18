-- Prove2me | Theorems.hex_0e.hex_16.Thm_GlobalTheory_HTPerf_skew_bijective
-- name    : GlobalTheory.HTPerf.skew_bijective
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T02:05:58.898371+00:00
-- url     : https://prove2.me/theorems/0e16291c-8966-548d-a496-bee29292f5ce
-- title:
--   HTPerf: skew bijective
-- statement:
--   The HTPerf construction uses the skew bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveDeRham.lean#L92-L211
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BijectiveDeRham.lean#L92-L211

import Mathlib
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_28.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupObjectLiftDividedPowers
import Definitions.hex_16.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorModOfTmul
import Definitions.hex_27.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianDualCrystal
import Definitions.hex_30.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrothendieckDeformationOfLifting
import Definitions.hex_50.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianSchemeLiftWithPrincipalLineBundle
import Definitions.hex_80.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEqOfRankAtStalk
import Definitions.hex_25.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMonHomIdPow
import Definitions.hex_29.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatSurjectiveGeomFibre
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Definitions.hex_ab.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BijectiveDeRham
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_IsoDesc_Eqns_ker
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
open scoped TensorProduct
open GlobalTheory.AbDual GlobalTheory.AbLaw GlobalTheory.CechPic
set_option autoImplicit false
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.HTPerf
open GlobalTheory.Published.GrothendieckMessing IsLocalRing
set_option maxHeartbeats 1600000

theorem GlobalTheory.HTPerf.skew_bijective : ∀ (p : ℕ) [Fact p.Prime] (D : GlobalTheory.UPel.HT.Datum p) (R : Type) [CommRing R] (b : GlobalTheory.UPel.HT.Base D R) (N : ℕ) (C C₀ : Type) [CommRing C] [IsLocalRing C] [IsArtinianRing C] [CommRing C₀] (π : C →+* C₀), Function.Surjective π → ∀ (hsq : RingHom.ker π ^ 2 = 0) (tR : R →+* C) (o₀ : GlobalTheory.UPel.HT.Obj b N (spMap π ≫ spMap tR)), ∀ φ : Crys (divided₂ hsq) (spMap π) o₀.A →ₗ[C] Crys (divided₂ hsq) (spMap π) o₀.A →ₗ[C] C, GlobalTheory.AbDual.IsCorrForm (divided₂ hsq) (spMap π) o₀.A o₀.A o₀.P φ → (∀ x y, φ x y = -φ y x) ∧ Function.Bijective φ := by sorry
