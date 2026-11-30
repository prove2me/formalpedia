-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.SncBase.Mdl.patch_invAdj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:44:42.873171+00:00
-- url     : https://prove2.me/submissions/30cc0219-9fbe-4d30-ad88-0f263f569e4f

import Mathlib
import Definitions.hex_9b.hex_49.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSncPatchRat
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_b8.hex_76.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIsLocalRingIsFractionRingStalk
import Definitions.hex_f5.hex_57.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsUnitIffUnitAt
import Definitions.hex_7d.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CharZeroCentreOfComplex
import Definitions.hex_b2.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularRingDeterminesComponentStatement
import Definitions.hex_2a.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_UnitAtOfMulRight
import Definitions.hex_87.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartPrimeGivesComponentStatement
import Definitions.hex_6d.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComponentGivesChartPrimeStatement
import Definitions.hex_66.hex_3c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocalizationsEqualBasicOpensStatement
import Definitions.hex_b1.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SmoothAdjoinInverseStatement
import Definitions.hex_de.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_KaehlerBasisAdjoinInverseStatement
import Definitions.hex_df.hex_09.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPatchBoundaryUnitsStatement
import Definitions.hex_78.hex_9a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryGeneratorUnitStatement
import Definitions.hex_32.hex_c0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncModelFromLocalPatchesStatement
import Definitions.hex_ed.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BoundaryPointsCoordsStatement
import Definitions.hex_d5.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsSncModelOfPatches
import Theorems.hex_da.hex_a5.Thm_GlobalTheory_CompanionTheory_Ar_SncBase_Mdl_isLocAt_invAdj
import Theorems.hex_13.hex_0f.Thm_GlobalTheory_T_kaehler_basis_adjoin_inverse
import Theorems.hex_cd.hex_e7.Thm_GlobalTheory_T_smooth_adjoin_inverse
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
namespace GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra ℚ Ω] {Pt Bd : Set (Subring Ω)} {e : ℕ} {A : Subalgebra ℚ Ω}
    {z : Fin e → A} {n : ℕ} (hA : IsSncPatch Pt Bd e A z n) {g : Ω} (hg : g ∈ A) (h0 : g ≠ 0) :
    ∃ z' : Fin e → invAdj A g, IsSncPatch Pt Bd e (invAdj A g) z' n ∧ ∀ i, (z' i : Ω) = z i := by
  let z' : Fin e → invAdj A g := fun i => ⟨z i, le_invAdj A g (z i).2⟩
  have hd := GlobalTheory.T.kaehler_basis_adjoin_inverse Ω A g hg h0 e z z' (fun _ => rfl) hA.li hA.span
  refine ⟨z', ⟨?_, GlobalTheory.T.smooth_adjoin_inverse Ω A g hg h0 hA.smooth, hA.le, hd.1, hd.2, ?_⟩, fun _ => rfl⟩
  · obtain ⟨S, hS⟩ := hA.fg
    classical
    refine ⟨insert g⁻¹ S, ?_⟩
    rw [Finset.coe_insert]
    apply le_antisymm
    · refine Algebra.adjoin_mono (Set.insert_subset_insert ?_)
      rw [← hS]
      exact Algebra.subset_adjoin
    · refine Algebra.adjoin_le (Set.insert_subset (Algebra.subset_adjoin (Set.mem_insert _ _)) ?_)
      rw [← hS]
      exact Algebra.adjoin_mono (Set.subset_insert _ _)
  · intro q hq
    obtain ⟨R, hR, hloc, hbd⟩ := hA.pts (primeUnder A g q) (Ideal.comap_isPrime _ _)
    refine ⟨R, hR, isLocAt_invAdj hg h0 hq hloc, hbd.trans ?_⟩
    exact exists_congr fun i => and_congr_right fun _ => Iff.rfl
end GlobalTheory.CompanionTheory.Ar.SncBase.Mdl
