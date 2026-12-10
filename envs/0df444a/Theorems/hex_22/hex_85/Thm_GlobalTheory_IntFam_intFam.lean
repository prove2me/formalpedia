-- Prove2me | Theorems.hex_22.hex_85.Thm_GlobalTheory_IntFam_intFam
-- name    : GlobalTheory.IntFam.intFam
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T19:17:49.961276+00:00
-- url     : https://prove2.me/theorems/22853bc0-722b-5d1c-8853-1e24705784fa
-- title:
--   Int Fam: int Fam
-- statement:
--   The Int Fam construction uses the int Fam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFineSectionFamilies.lean#L21-L136
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFineSectionFamilies.lean#L21-L136

import Mathlib
import Definitions.hex_d1.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralCharts
import Definitions.hex_d4.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueCoeffsStableBasisStatement
import Definitions.hex_09.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StableBasisNonvanishingClosedPointStatement
import Definitions.hex_89.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MultiplierPowerUnitConstantStatement
import Definitions.hex_83.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorMultiplierPowerStatement
import Definitions.hex_c4.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratorCorrespondencePullbackStatement
import Definitions.hex_66.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineSectionFamilies
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination GlobalTheory.UU Formalism.L2.Pj
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.IntFam
open GlobalTheory.ZH.AdaptedSpan

theorem GlobalTheory.IntFam.intFam : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], IsCN R →
    ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G]
      [IsCommMonObj G], IsSemiAbelian G → Unif (maximalIdeal R) D A G → ∀ N : ℕ, 1 ≤ N → FineData D.toPre N →
    ∃ (n : ℕ) (Φ : Fin n → Fam D.toPre (FractionRing R) N) (f : Fin n → ∀ α, SecAb D.toPre N α),
      (∀ i α, GeneratorPullback.SecScal D.toPre.P.L (DegPre.famφ D.toPre (FractionRing R) α) (DegPre.famε N) ((Φ i).s α)
        (D.toPre.famφB α) (DegPre.famε N) (f i α) (DegPre.prB D.toPre (FractionRing R)).left 1) ∧
      LinearIndependent (FractionRing R) Φ ∧ Submodule.span (FractionRing R) (Set.range Φ) = ⊤ ∧
      ∀ c : Fin n → R, (∃ i, c i ∉ maximalIdeal R) →
        ∃ (α : D.toPre.X) (j : Fin 4 → D.toPre.P.L.ι) (b : D.toPre.P.A.left),
          D.toPre.P.A.hom b = closedPoint R ∧
          b ∈ D.toPre.P.A.left.basicOpen ((∑ i, c i • f i α).f j) := by sorry
