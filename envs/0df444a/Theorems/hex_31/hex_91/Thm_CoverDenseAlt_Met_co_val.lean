-- Prove2me | Theorems.hex_31.hex_91.Thm_CoverDenseAlt_Met_co_val
-- name    : CoverDenseAlt.Met.co_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T11:23:25.003376+00:00
-- url     : https://prove2.me/theorems/3191ab3c-c179-51f1-8366-b73fdd44e093
-- title:
--   Met: co val
-- statement:
--   The Met construction uses the co val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/FrameBasis.lean#L259-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AmpleLineBundles/FrameBasis.lean#L259-L273

import Definitions.hex_44.hex_02.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalAtLocalRing
import Definitions.hex_74.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFrameSpecializes
import Definitions.hex_52.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SegreChartBundle
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_db.hex_1c.Def_Development_WeilBound_CoreStatements_AmpleLineBundles_FrameBasis
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CoverDenseAlt CoverDenseAlt.Met
open GlobalTheory.CompanionTheory.Ar.RootHt
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {G : Over X} [GrpObj G]
  {Li : Type} [AddCommGroup Li] [Module Ω Li] {r : ℕ}

theorem CoverDenseAlt.Met.co_val [IsCommMonObj G] [Smooth G.hom] (hξ : IsCptGen ξ) (M : LieModel G ξ Li)
    (B : Module.Basis (Fin r) Ω Li) (z : Sp ℂ ⟶ X) (h : genPt ξ ⤳ centre z)
    (hB : M.lat.IsFrameAt B ⟨centre z, h⟩) {e : Li} {v : epsAt z ⟶ G} (hv : M.ValAt z e v) (i : Fin r) :
    ValAt ξ z (B.repr e i) (co M B z v i) := by sorry
