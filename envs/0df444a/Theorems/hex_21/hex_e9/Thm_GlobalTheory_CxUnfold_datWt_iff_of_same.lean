-- Prove2me | Theorems.hex_21.hex_e9.Thm_GlobalTheory_CxUnfold_datWt_iff_of_same
-- name    : GlobalTheory.CxUnfold.datWt_iff_of_same
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T15:49:33.487333+00:00
-- url     : https://prove2.me/theorems/21e9a9f5-d191-5f17-8e4c-1e98587cb4cc
-- title:
--   Cx Unfold: dat Wt iff of same
-- statement:
--   The Cx Unfold construction uses the dat Wt iff of same property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrbitsCxFNeZero.lean#L82-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteOrbitsCxFNeZero.lean#L82-L103

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_ae.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToVInjective
import Definitions.hex_99.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixLineConjIff
import Definitions.hex_23.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMonicBoundedPolynomials
import Definitions.hex_34.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundedDenominatorIntegralPower
import Definitions.hex_bc.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BtOrderIsHopfOrderNoetherian
import Definitions.hex_3d.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolyPadicBounded
import Definitions.hex_63.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MinpolyBoundedDenominators
import Definitions.hex_16.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudeFactorFormGroupBoundedOfTestSupportStatement
import Definitions.hex_84.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitConjOfMinpolyEq
import Definitions.hex_0d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedConjugatesAlgebraRelation
import Definitions.hex_4a.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrbitalSupportFinitePrimeSet
import Definitions.hex_85.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalH1TrivialIffRationalNorm
import Definitions.hex_91.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteUnitaryTorusNormClassesAtAllPlaces
import Definitions.hex_3c.hex_e8.Def_ReciprocityTheory_ClassFieldTheory_LocalClassField_RecCyclic
import Definitions.hex_34.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegularElementSeparableMinpoly
import Definitions.hex_f7.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianPositivityInvariant
import Definitions.hex_6e.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PositiveEigenvectorOfSimilitudeUnique
import Definitions.hex_f8.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SylvesterInertiaInvariance
import Definitions.hex_6b.hex_c0.Def_GroundTheory_AutomorphicForms_Anisotropic
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_T2SpaceAfP
import Definitions.hex_79.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteRingNormFormSurjective
import Definitions.hex_9e.hex_68.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLocalComponentEigenvectorAtSplitPlaceIsoty
import Definitions.hex_43.hex_bc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchMu
import Definitions.hex_6f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TensorMapEigenvalueNormBound
import Definitions.hex_16.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetAwayP
import Definitions.hex_c3.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrbitsCxFNeZero
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.CxUnfold
variable {p : ℕ} [Fact p.Prime] {G : HTGroup p} {v : InfinitePlace G.F} {β : G.Cˣ} {x : (AfP p ⊗[ℚ] G.C)ˣ}
  {t : (AfP p)ˣ} {hx : Triv G (AfP p) β x t} {Kf : Subgroup G.GAf} {K' : Subgroup (Gr G 1)}
variable (G v β x t hx Kf K')

theorem GlobalTheory.CxUnfold.datWt_iff_of_same {f : G.GAf → ℂ} {f' : Gr G 1 → ℂ} (hf : ∀ k ∈ Kf, ∀ g, f (k⁻¹ * g * k) = f g)
    (hf' : ∀ k ∈ K', ∀ g, f' (k⁻¹ * g * k) = f' g) {a b : Dat G v β} (h : Same G v β x t hx Kf K' a b) :
    DatWt G v β x t hx f f' a ↔ DatWt G v β x t hx f f' b := by sorry
