-- Prove2me | Theorems.hex_0f.hex_e4.Thm_LevelTowerAlt_LocalPrimeBound_lie_cast
-- name    : LevelTowerAlt.LocalPrimeBound.lie_cast
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:11:00.066284+00:00
-- url     : https://prove2.me/theorems/0fe4a207-0064-5970-a6ba-9f5fd26186c6
-- title:
--   Local Prime Bound: lie cast
-- statement:
--   The Local Prime Bound construction uses the lie cast property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/InFibreLoc.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/InFibreLoc.lean#L26-L33

import Mathlib
import Definitions.hex_42.hex_40.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_NormBound
import Definitions.hex_a7.hex_ab.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AevalCyclotomic
import Definitions.hex_f1.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionFieldStatement
import Definitions.hex_05.hex_b3.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_InFibreLoc
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
set_option backward.isDefEq.respectTransparency false
noncomputable section
open LevelTowerAlt LevelTowerAlt.LocalPrimeBound

theorem LevelTowerAlt.LocalPrimeBound.lie_cast {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {G : Over X} [GrpObj G] {Li : Type}
    [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li) {F V : Type} [Field F] [AddCommGroup V] [Module F V]
    {w w' : Sp F ⟶ X} (h : w = w') (ML : LieModel G w V) {O : Type} [CommRing O] (act : O → (G ⟶ G))
    (ρ : O →+* Module.End F V) (hact : ML.IsActOf act ρ) :
    ∃ MC : LieModel G w' V, (∀ x, (MC.pt x).left = (ML.pt x).left) ∧
      (∀ e x, M.ValAt w' e (MC.pt x) ↔ M.ValAt w e (ML.pt x)) ∧ MC.IsActOf act ρ := by sorry
