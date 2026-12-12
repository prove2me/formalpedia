-- Prove2me | Theorems.hex_32.hex_23.Thm_GlobalTheory_ArcLieCoord_comb_tan
-- name    : GlobalTheory.ArcLieCoord.comb_tan
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:22:43.48736+00:00
-- url     : https://prove2.me/theorems/3223e386-bb42-59b3-aa41-a8fca9f2ec3b
-- title:
--   Arc Lie Coord: comb tan
-- statement:
--   The Arc Lie Coord construction uses the comb tan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ArcLieBasisExponentialCoordsHasSum.lean#L22-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ArcLieBasisExponentialCoordsHasSum.lean#L22-L41

import Mathlib
import Definitions.hex_b3.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PushInvertibleModelOfIso
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_ee.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_KeyAtIffExistsKeyAtVia
import Definitions.hex_87.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombSnd
import Definitions.hex_19.hex_87.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DerivativesSeparateLieBasisCoeffsCartesianStatement
import Definitions.hex_90.hex_08.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_FrameMatrixHasSum
import Definitions.hex_d7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_IsLieCombIffProd
import Definitions.hex_af.hex_e7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_LiePush
import Definitions.hex_5c.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLaw
import Definitions.hex_9e.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArcLieBasisExponentialCoordsHasSum
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_27.hex_3e.Thm_GlobalTheory_FlagMod_le_preimage_comp
import Theorems.hex_db.hex_bd.Thm_GlobalTheory_Toroidal_IsMonomial_tau
import Theorems.hex_31.hex_97.Thm_GlobalTheory_UnifDifferential_le_preimage_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam GlobalTheory.LocM
open GlobalTheory.FlagMod (GChart ev tau tau_le le_preimage_comp)
open scoped LaurentSeries
noncomputable section
open GlobalTheory GlobalTheory.ArcLieCoord
open MonoidalCategory CartesianMonoidalCategory MonObj Filter GlobalTheory.ArcLie

theorem GlobalTheory.ArcLieCoord.comb_tan {R : Type} [CommRing R] {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] {n : ℕ}
    (v : Fin n → (epsR R ⟶ G)) (hv : ∀ k, IsTangent (v k)) (c : Fin n → R) (w : epsR R ⟶ G) (hc : IsLieComb c v w) :
    IsTangent w := by sorry
