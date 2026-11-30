-- Prove2me | Theorems.hex_2f.hex_c6.Thm_GlobalTheory_CM_NumInh_exists_key
-- name    : GlobalTheory.CM.NumInh.exists_key
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:16:50.041762+00:00
-- url     : https://prove2.me/theorems/2fc62537-e2c9-529e-a519-a95b98478641
-- title:
--   Num Inh: exists key
-- statement:
--   The Num Inh construction uses the exists key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/DimPosOfHasType.lean#L38-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/PrincipalLattices/DimPosOfHasType.lean#L38-L47

import Mathlib
import Definitions.hex_43.hex_f4.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_CmHostBarHalfIntegerGenerator
import Definitions.hex_64.hex_0b.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_ExistsPrincipalLattice
import Definitions.hex_d5.hex_07.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieBasisIffIsUnitDet
import Definitions.hex_72.hex_99.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsLinearOfIsMonHom
import Definitions.hex_be.hex_97.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolCountableAndTangentExt
import Definitions.hex_8c.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsSecGeneric
import Definitions.hex_bf.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_NonemptyPolAVGenericFibreWithLieBasis
import Definitions.hex_1c.hex_af.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LinearIndependentOfIsLieBasis
import Definitions.hex_4f.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveRestrictPointsOfEtaleOfHenselian
import Definitions.hex_b0.hex_76.Def_Development_AbelianVarietyTheory_Statements_PrincipalLattices_DimPosOfHasType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.NumInh
variable {K : Type} [Field K] [NumberField K]

theorem GlobalTheory.CM.NumInh.exists_key (hT : Out.SecTwistSt) {P : Out.PolAV (Sp (𝓞 K))} (F : GenFib P) :
    ∃ (rig : LB.Gen (F.P₀.L.pull (eSec F.P₀.A))) (th : F.P₀.L.Sec), rig.IsGen ∧
      ∀ s : Sp K, ∃ x : F.P₀.A.left, F.P₀.A.hom x = s ∧ x ∈ Out.nonzeroLocus th := by sorry
