-- Prove2me | solution 1 for GlobalTheory.ArcCM.NormTie.exists_isLieNormAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:41:52.391358+00:00
-- url     : https://prove2.me/submissions/b48fe49d-8e6e-4b4d-893c-2bf4f320a1eb

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_6c.hex_85.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_DegenerationDataBaseChangesExistPid
import Definitions.hex_41.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_DualNumberRingHomExt
import Definitions.hex_3e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_ExistsKeyPBOn
import Definitions.hex_8a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_PolFibreIdCompCancel
import Definitions.hex_7d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsIsPolFibreOfKeyPB
import Definitions.hex_5b.hex_38.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_FormEqPiMulHermForm
import Definitions.hex_f4.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_EqZeroOfPow
import Definitions.hex_22.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsFibreOfIffIsPolFibre
import Definitions.hex_6a.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LamLenOfIsHerm
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_5a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_CmMetrisedLineLengthsEqSectionLieNorms
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_15.hex_99.Thm_GlobalTheory_polFibre_id_comp_cancel
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FreeQuotientRank
open Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt Formalism.L2.LamCM GlobalTheory GlobalTheory.ArcQ GlobalTheory.LamF GlobalTheory.ArcCM
open scoped LaurentSeries ComplexOrder
open GlobalTheory GlobalTheory.ArcCM GlobalTheory.ArcCM.NormTie
namespace GlobalTheory.ArcCM.NormTie
theorem _root_.solution (hU : ThetaUnifAV) (P : Out.PolAV (Sp ℂ)) (v : epsR ℂ ⟶ P.A) (hv : IsTangent v) :
    ∃ (u : HolUnif P.A P.L P.g) (Hm : Matrix (Fin P.g) (Fin P.g) ℂ) (χ : u.Λ → ℂ) (z : Fin P.g → ℂ),
      u.IsAH Hm χ ∧ u.IsDiff z v ∧
        Arch.IsLieNormAt P v (RingHom.id ℂ) (Real.log (Real.pi * (hermForm Hm z z).re) / 2) := by
  obtain ⟨rig, hr⟩ := P.rigid
  obtain ⟨u, Hm, χ, -, hA, -, hd, -⟩ := hU P rig hr
  obtain ⟨z, hz, -⟩ := hd v hv
  obtain ⟨h₁, h₂⟩ := GlobalTheory.polFibre_id_comp_cancel.1 ℂ P v
  obtain ⟨w, hw⟩ := LBIso.symm h₁.2.2
  exact ⟨u, Hm, χ, z, hA, hz, P, _, w, v, h₁.2.1, hw, h₂, u, Hm, χ, z, hA, hz, rfl⟩
end GlobalTheory.ArcCM.NormTie
