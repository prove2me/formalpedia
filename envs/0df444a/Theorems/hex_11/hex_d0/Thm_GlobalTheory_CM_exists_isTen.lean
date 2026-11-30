-- Prove2me | Theorems.hex_11.hex_d0.Thm_GlobalTheory_CM_exists_isTen
-- name    : GlobalTheory.CM.exists_isTen
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T03:28:39.47034+00:00
-- url     : https://prove2.me/theorems/11d0f829-d532-55ec-8b28-51cdfd5dd674
-- title:
--   CM: exists is Ten
-- statement:
--   The CM construction uses the exists is Ten property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsCmTensorLatticeCurvePrincipalTriple.lean#L22-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsCmTensorLatticeCurvePrincipalTriple.lean#L22-L70

import Mathlib
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_9a.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegersOfCmFieldConjStructure
import Definitions.hex_a8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsUniqueCmHermitianLatticeFormStatement
import Definitions.hex_b6.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsTensorBundle
import Definitions.hex_16.hex_17.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_TensorPairingIdentityOfPureTensors
import Definitions.hex_44.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_KTrivOfPerfect
import Definitions.hex_0a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_RelAmpleLineBundleOfPositiveHermitianCmFormStatement
import Definitions.hex_d5.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CmTensorSmoothOfRelativeDimensionStatement
import Definitions.hex_55.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ObjIsAbelianSchemeDimRigidifiedSym
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_23.hex_59.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsCmTensorLatticeCurvePrincipalTriple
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
open GlobalTheory GlobalTheory.CM
noncomputable section
open GlobalTheory GlobalTheory.CM

theorem GlobalTheory.CM.exists_isTen : Out.Laws → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (R : Type) [CommRing R] [IsNoetherianRing R] (ω : R) (C : Ell H R ω) (D : Datum H) (ε : ℤˣ) (h : D.La → D.La → OK H), IsKForm D ε h → (∀ x : D.La, x ≠ 0 → 0 < (ε : ℤ) * D.EF (H.w0 • x) x) → ∃ T : PAT H (Sp R), Nonempty (IsTen C D h T) ∧ T.g = Module.finrank ℚ E / 2 * (D.p + D.q) := by sorry
