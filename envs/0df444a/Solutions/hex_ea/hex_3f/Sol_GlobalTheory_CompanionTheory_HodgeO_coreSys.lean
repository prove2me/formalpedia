-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HodgeO.coreSys
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:31:16.448853+00:00
-- url     : https://prove2.me/submissions/94d794fc-23cd-4f58-a519-d5c32fb85034

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_e2.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WedgeTransport
import Theorems.hex_50.hex_42.Thm_GlobalTheory_CompanionTheory_HodgeO_hopf_false
import Theorems.hex_b7.hex_ad.Thm_GlobalTheory_CompanionTheory_HodgeO_steinU
import Theorems.hex_94.hex_99.Thm_GlobalTheory_CompanionTheory_HodgeO_vbSys
import Theorems.hex_0a.hex_d8.Thm_GlobalTheory_CompanionTheory_HodgeO_finFib
import Theorems.hex_ad.hex_92.Thm_GlobalTheory_CompanionTheory_HodgeO_wedgeFib

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HodgeO
namespace GlobalTheory.CompanionTheory.HodgeO
theorem _root_.solution (hD : DescentSt) (hL : LowSt) (hS : SysBCSt) (hSt : SteinSt) (hH1 : H1StructureBundle)
    (hWF : WedgeFieldSt) (hHopf : HopfSt) (hPH1 : PerfectH1BaseChange) (hPH2 : PerfectH2FromFibres) (hWO : WedgeOfSt)
    {R : Type} [CommRing R] (A : Over (Sp R)) [GrpObj A] (g : ℕ) (hA : IsAbelianScheme A)
    (hg : SmoothOfRelativeDimension g A.hom) {P : Type} [SemilatticeInf P] [Finite P] (S : Sys A.left P)
    (hPf : Perf (OSys A.hom S)) : H1CommutesBaseChange (OSys A.hom S) ∧ Wedge (OSys A.hom S) := by
  have hSU := steinU hD hL hS hSt A g hA hg S
  have hV := vbSys hD hL hH1 A g hA hg S
  have hB : H1CommutesBaseChange (OSys A.hom S) := hPH1 R P (OSys A.hom S) g hPf hSU hV fun k _ _ ↦
    finFib hD hL hS hH1 A g hA hg S k
  obtain ⟨h2, hs⟩ := hPH2 R P (OSys A.hom S) g hPf hSU hV hB fun k _ _ ↦
    wedgeFib hD hL hS hWF A g hA hg S k
  exact ⟨hB, hWO R P (OSys A.hom S) g (hopf_false (hHopf R A g hA hg P S)) hV hB h2 hs⟩
end GlobalTheory.CompanionTheory.HodgeO
