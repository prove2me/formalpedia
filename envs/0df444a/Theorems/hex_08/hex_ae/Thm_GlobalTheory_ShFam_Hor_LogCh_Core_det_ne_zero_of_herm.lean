-- Prove2me | Theorems.hex_08.hex_ae.Thm_GlobalTheory_ShFam_Hor_LogCh_Core_det_ne_zero_of_herm
-- name    : GlobalTheory.ShFam.Hor.LogCh.Core.det_ne_zero_of_herm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T02:08:46.728735+00:00
-- url     : https://prove2.me/theorems/08ae5510-ae23-58d4-9ed1-94466832f730
-- title:
--   Core: det ne zero of herm
-- statement:
--   The Core construction uses the det ne zero of herm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicLatticeBasisPunctPolydiscCoverP.lean#L80-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsHolomorphicLatticeBasisPunctPolydiscCoverP.lean#L80-L83

import Mathlib
import Definitions.hex_b3.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLatBasisZero
import Definitions.hex_dd.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanPeriodLatticeComplexSemiAbelianEqTopStatement
import Definitions.hex_b6.hex_82.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoisotropicSublatticeOfTorsionCountStatement
import Definitions.hex_d5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConstIntegralCoordsLatticeSectionStatement
import Definitions.hex_a4.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGlobalHolomorphicLatticeBasisConvexStatement
import Definitions.hex_78.hex_17.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PeriodsPolyGrowthOfBoundedCoisotropicStatement
import Definitions.hex_1d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAnalyticLocalLatticeBasisStatement
import Definitions.hex_db.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PunctPolydiscUniversalCoverOpenConvexExpAnalyticStatement
import Definitions.hex_35.hex_53.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PullbackAnalyticStatement
import Definitions.hex_95.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DetNeZeroOfImHermFormIntegralRealBasisStatement
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RatLinearIndependentCoordsOfRealIndependentStatement
import Definitions.hex_e9.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundedCombinationOfSpanCoordinateRowsStatement
import Definitions.hex_2d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsHolomorphicLatticeBasisPunctPolydiscCoverP
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.ShFam.Hor.LogCh GlobalTheory.ShFam.Hor.LogCh.Core

theorem GlobalTheory.ShFam.Hor.LogCh.Core.det_ne_zero_of_herm (g r : ℕ) (Hm : Matrix (Fin g) (Fin g) ℂ) (lam : Fin r → Fin g → ℂ)
    (M : Matrix (Fin r) (Fin r) ℤ) : (∀ u : Fin g → ℂ, u ≠ 0 → 0 < (hermForm Hm u u).re) → LinearIndependent ℝ lam →
    Submodule.span ℝ (Set.range lam) = ⊤ → (∀ i j, (hermForm Hm (lam i) (lam j)).im = M i j) → M.det ≠ 0 := by sorry
