-- Prove2me | Theorems.hex_36.hex_7e.Thm_GlobalTheory_SiegThQF_finite_thData
-- name    : GlobalTheory.SiegThQF.finite_thData
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T11:49:45.011141+00:00
-- url     : https://prove2.me/theorems/367e2e36-1682-5ae1-b919-8a02ae64a542
-- title:
--   Sieg Th QF: finite th Data
-- statement:
--   The Sieg Th QF construction uses the finite th Data property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelThetaMapDeepLevelFiniteFibres.lean#L47-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelThetaMapDeepLevelFiniteFibres.lean#L47-L64

import Mathlib
import Definitions.hex_6e.hex_18.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotSymEOfNe
import Definitions.hex_9c.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnifAlong
import Definitions.hex_1d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinitePointsCycAway
import Definitions.hex_55.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SharpPolarizationPullbackStable
import Definitions.hex_e3.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaPointDeterminesAndEndDeterminedTorsion
import Definitions.hex_49.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveHomogeneousCoordsBasicPropertiesStatement
import Definitions.hex_59.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectiveHomogeneousCoordsFieldDetermineDescendStatement
import Definitions.hex_ab.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaSymmetricFunctionsDegreeFactorialScaledFiniStatement
import Definitions.hex_e6.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsThetaConstantListAlgClosedStatement
import Definitions.hex_fd.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipallyPolarisedFibreExistsGeneratorStableStatement
import Definitions.hex_07.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasThetaConstantsTwoLevelsMoveCartesianStatement
import Definitions.hex_88.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLevelThetaPointOfThetaConstantsLevelSquareStatement
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_32.hex_e8.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_FiniteDimensionalBase
import Definitions.hex_ff.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_67.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteSiegelPointsE8ThetaPowerStatement
import Definitions.hex_1c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelThetaMapDeepLevelFiniteFibres
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.ZH GlobalTheory.UMin GlobalTheory.SiegTh Classical
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.SiegThQF

theorem GlobalTheory.SiegThQF.finite_thData {g n : ℕ} (hn : 2 ≤ n) (F : SFam g n (zetaAway n)) (W : Matrix (Fin 8) (Fin 8) ℤ) (hW : IsE8 W)
    (ℓ h j : ℕ) (hℓ : ℓ.Prime) (ho : Odd ℓ) (hj : 4 ≤ j) (hbig : ((ℓ ^ 2) ^ 2) ^ h * h.factorial < ℓ ^ j)
    (K : Type) [Field K] [IsAlgClosed K] (hl : ((ℓ : ℕ) : K) ≠ 0) (ze : Γ(Sp K, ⊤)ˣ)
    (v : (Fin (2 * h) → ZMod ((ℓ ^ j) ^ 2)) → Γ((baseOver (Sp K)).left, ⊤)) :
    Set.Finite {y : Sp K ⟶ F.X | ThData F W y h (ℓ ^ j) ze v} := by sorry
