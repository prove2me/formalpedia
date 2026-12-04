-- Prove2me | Theorems.hex_26.hex_33.Thm_GlobalTheory_LieUnif_trace_lie
-- name    : GlobalTheory.LieUnif.trace_lie
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T10:15:40.802945+00:00
-- url     : https://prove2.me/theorems/26338461-cd91-516a-8797-12b2d143a45e
-- title:
--   Lie Unif: trace lie
-- statement:
--   The Lie Unif construction uses the trace lie property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GenericLieMultiplicitiesUniformisedGroup.lean#L58-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/GenericLieMultiplicitiesUniformisedGroup.lean#L58-L77

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_ef.hex_78.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ExistsRosatiGen
import Definitions.hex_41.hex_aa.Def_Formalism_LocalToGlobal_ProjectiveLattices_OneLtAbsNormReal
import Definitions.hex_ca.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsRootOfIsAlgClosed
import Definitions.hex_c2.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsMulEqSmulOne
import Definitions.hex_35.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsConstantEigenbasisTangentArc
import Definitions.hex_c4.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericLieMultiplicitiesUniformisedGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LieUnif
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Serre GlobalTheory.EigenSplit Matrix
open ReciprocityTheory.ChartRestriction.G.Chart (prodPts)
open scoped CategoryTheory.Obj

theorem GlobalTheory.LieUnif.trace_lie {A O : Type} [CommRing A] [CommRing O] {G : Over (Sp A)} [GrpObj G] [IsCommMonObj G] {n : ℕ}
    {v : Fin n → (epsR A ⟶ G)} (hv : IsLieBasis v) (act : OAct O G) (x : O) (M : Matrix (Fin n) (Fin n) A)
    (hM : ∀ c, prodPts (c ᵥ* M) v = prodPts c v ≫ act.act x) :
    haveI := Module.Free.of_basis (Lie.basis act hv)
    haveI := Module.Finite.of_basis (Lie.basis act hv)
    LinearMap.trace A (Lie act) (Module.toModuleEnd A (Lie act) x) = M.trace := by sorry
