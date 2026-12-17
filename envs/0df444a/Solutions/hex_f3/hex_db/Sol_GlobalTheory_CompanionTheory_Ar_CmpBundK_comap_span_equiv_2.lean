-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.Ar.CmpBundK.comap_span_equiv
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T22:24:27.355943+00:00
-- url     : https://prove2.me/submissions/f745658f-b0f8-49c0-b85c-ffe39cdefe9a

import Mathlib
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_0a.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_EventuallyOneTmulAdicIntegralCoords
import Definitions.hex_64.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsIntegralAdeleLimitCompatibleIntSystem
import Definitions.hex_52.hex_11.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SemiabelianLieLatticeAgree
import Definitions.hex_19.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalCodimOneStalkDvrStatement
import Definitions.hex_79.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeTateDualEqOfOmegaEqStatement
import Definitions.hex_27.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEqOfCodimOneEqStatement
import Definitions.hex_db.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtNoetherianModelNoetherianStatement
import Definitions.hex_2c.hex_12.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LatticeStalkDvrTwistedModels
import Definitions.hex_f1.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushEquivSymmLeft
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_97.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_RelAmpleOfLocallyOnBase
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_53.hex_fd.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_TwistedBundlesMatchModels
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.CmpBundK
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
theorem _root_.solution {Ω : Type} [Field Ω] {F F' : Type} [AddCommGroup F] [Module Ω F] [AddCommGroup F']
    [Module Ω F'] (R : Subring Ω) (φ : F' ≃ₗ[Ω] F) (T : Set F) :
    (Submodule.span R T).comap (φ.toLinearMap.restrictScalars R) = Submodule.span R (φ ⁻¹' T) := by
  have e : (φ.toLinearMap.restrictScalars R) =
      ((φ.restrictScalars R : F' ≃ₗ[R] F) : F' →ₗ[R] F) := rfl
  rw [e, Submodule.comap_equiv_eq_map_symm, Submodule.map_span]
  congr 1
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    show φ (φ.symm y) ∈ T
    rw [φ.apply_symm_apply]; exact hy
  · intro hx
    exact ⟨φ x, hx, φ.symm_apply_apply x⟩
