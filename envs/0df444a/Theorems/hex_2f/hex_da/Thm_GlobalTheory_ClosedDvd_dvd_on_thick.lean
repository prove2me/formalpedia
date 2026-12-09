-- Prove2me | Theorems.hex_2f.hex_da.Thm_GlobalTheory_ClosedDvd_dvd_on_thick
-- name    : GlobalTheory.ClosedDvd.dvd_on_thick
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T17:33:02.584668+00:00
-- url     : https://prove2.me/theorems/2fda59fd-9dd3-56b3-bae4-992127d35ca3
-- title:
--   Closed Dvd: dvd on thick
-- statement:
--   The Closed Dvd construction uses the dvd on thick property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpansionScaledSectionCoordinates.lean#L144-L163
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpansionScaledSectionCoordinates.lean#L144-L163

import Mathlib
import Definitions.hex_3f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SvalUpSec
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CstDvdOfCstMulEqZero
import Definitions.hex_fc.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtA
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_e7.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionScaledSectionCoordinates
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.ClosedDvd

theorem GlobalTheory.ClosedDvd.dvd_on_thick {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D : DegData R I}
    {A : PolAV (Sp (FractionRing R))} {G : Over (Sp R)} [GrpObj G] [IsCommMonObj G] (U : UnifPre I D A G) (e k : ℕ)
    (σ : H0 U.LG.L k) (f f' : ∀ α, D.toPre.SecB k α) (r : R) (hf : ∀ α, SecIsMul D.toPre.P.A.hom r (f' α) (f α))
    (hE : U.ExpandsAt e k σ f') (y : (thickObj R I e G).left) (jL : U.LG.L.ι) (hy : fGl I G e y ∈ U.LG.L.U jL) :
    cst (fGl I G e ≫ G.hom) y r ∣ sv U k σ (fGl I G e) y jL := by sorry
