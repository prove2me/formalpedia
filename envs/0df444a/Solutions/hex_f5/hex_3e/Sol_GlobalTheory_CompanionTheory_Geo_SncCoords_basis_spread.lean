-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Geo.SncCoords.basis_spread
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-11T04:59:39.107695+00:00
-- url     : https://prove2.me/submissions/46a2aded-27b8-4c84-902b-e47d916ca6c6

import Mathlib
import Definitions.hex_f8.hex_01.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_BlowupProjections_BlowupProjStatement
import Definitions.hex_e1.hex_5c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_DimSplitPf
import Definitions.hex_8b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoordinatesExtendingRegularParameters
import Definitions.hex_0f.hex_75.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_KaehlerBasisSpreadsToNeighbourhoodStatement
import Definitions.hex_0b.hex_3e.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothLocalRingFreeDifferentialsStatement
import Definitions.hex_73.hex_81.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RegularSequenceGermsRegularLocalStatement
import Definitions.hex_1b.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_KaehlerBasisOnLocalizationAwayStatement
import Definitions.hex_cf.hex_e1.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HasSncCoordsOfLocal
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_ea.hex_4c.Thm_GlobalTheory_T_kaehler_basis_spreads_to_neighbourhood


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Geo GlobalTheory.CompanionTheory.Geo.SncCoords
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R ReciprocityTheory.ChartRestriction.G.Geo.ResK
namespace GlobalTheory.CompanionTheory.Geo.SncCoords
theorem _root_.solution (K A : Type) [Field K] [CommRing A] [Algebra K A] [Algebra.FinitePresentation K A]
    (P : Ideal A) [P.IsPrime] {n : ℕ} (x : Fin n → A)
    (hx : LinearIndependent (Localization.AtPrime P)
        (fun i => KaehlerDifferential.D K (Localization.AtPrime P) (algebraMap A _ (x i))) ∧
      Submodule.span (Localization.AtPrime P)
        (Set.range fun i => KaehlerDifferential.D K (Localization.AtPrime P) (algebraMap A _ (x i))) = ⊤) :
    ∃ s ∉ P, ∀ (B : Type) [CommRing B] [Algebra A B] [Algebra K B] [IsScalarTower K A B]
      [IsLocalization.Away s B],
      LinearIndependent B (fun i => KaehlerDifferential.D K B (algebraMap A B (x i))) ∧
        Submodule.span B (Set.range fun i => KaehlerDifferential.D K B (algebraMap A B (x i))) = ⊤ := GlobalTheory.T.kaehler_basis_spreads_to_neighbourhood K A P x hx
end GlobalTheory.CompanionTheory.Geo.SncCoords
