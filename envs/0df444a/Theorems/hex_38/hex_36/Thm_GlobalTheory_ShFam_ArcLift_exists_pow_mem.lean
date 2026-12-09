-- Prove2me | Theorems.hex_38.hex_36.Thm_GlobalTheory_ShFam_ArcLift_exists_pow_mem
-- name    : GlobalTheory.ShFam.ArcLift.exists_pow_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T18:11:20.676437+00:00
-- url     : https://prove2.me/theorems/38363f68-0543-50bf-9d45-0c0a8d320bf9
-- title:
--   Arc Lift: exists pow mem
-- statement:
--   The Arc Lift construction uses the exists pow mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicFrameOrbitLiftOfArc.lean#L189-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicFrameOrbitLiftOfArc.lean#L189-L246

import Mathlib
import Definitions.hex_9b.hex_09.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MonoSpMapRingOfIntegersAlt
import Definitions.hex_cb.hex_60.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsGenericComponentPointsOffMeagre
import Definitions.hex_cb.hex_00.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLevelBlockOfEq
import Definitions.hex_a1.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_CongruenceActionMemFrameOrbit
import Definitions.hex_9d.hex_26.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_FamilyUnifFibreLatticeEqOfPullback
import Definitions.hex_92.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ArcOffBoundaryDescendsToModuliLocalizationStatement
import Definitions.hex_6b.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GermSectionsHalfPlaneGlobalSectionStatement
import Definitions.hex_97.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstSubstitutionOfHolomorphicFamiliesStatement
import Definitions.hex_91.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFramesSamePeriodCoordinatesStatement
import Definitions.hex_ee.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnipotentTriangularOfPeriodCoordinatesEqStatement
import Definitions.hex_46.hex_85.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicFrameOrbitLiftOfArc
import Theorems.hex_5e.hex_fe.Thm_Formalism_L2_Pj_LieAlg_herm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ShFam GlobalTheory.ShFam.BdArc Filter Topology
open ReciprocityTheory.ChartRestriction.G.FD (Data Frame Bor rmul lact mat col dmin Wt)
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.ArcLift
open scoped Matrix

theorem GlobalTheory.ShFam.ArcLift.exists_pow_mem {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
    (D : Datum H) {r : ℕ} (X : Data E r) (φ : D.La ≃ₗ[𝓞 E] X.Λ)
    (hef : ∀ a b, ((D.EF a b : ℤ) : ℚ) =
      Algebra.trace ℚ E (-X.ξ0 * ReciprocityTheory.ChartRestriction.G.FD.herm X.Gm (φ a : Fin r → E) (φ b)))
    (δ : D.La ≃ₗ[𝓞 E] D.La) (hδ : ∀ a b, D.EF (δ a) (δ b) = D.EF a b) :
    ∃ M : ℕ, 0 < M ∧ ∃ γ ∈ X.Γ,
      ∀ a, (γ : Matrix (Fin r) (Fin r) E) *ᵥ (φ ((δ ^ M) a) : Fin r → E) = (φ a : Fin r → E) := by sorry
