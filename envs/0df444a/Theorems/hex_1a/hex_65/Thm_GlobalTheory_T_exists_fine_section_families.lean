-- Prove2me | Theorems.hex_1a.hex_65.Thm_GlobalTheory_T_exists_fine_section_families
-- name    : GlobalTheory.T.exists_fine_section_families
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-09T21:09:28.709556+00:00
-- url     : https://prove2.me/theorems/1a6595b2-b28f-53a2-a975-21fe8db0784d
-- title:
--   T: exists fine section families
-- statement:
--   The T construction uses the exists fine section families property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFineSectionFamiliesStatement.lean#L10-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsFineSectionFamiliesStatement.lean#L10-L21

import Mathlib
import Definitions.hex_66.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineSectionFamilies
import Definitions.hex_3f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SvalUpSec
import Definitions.hex_0f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFineSectionFamiliesStatement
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
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_fine_section_families : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], IsCN R →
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
