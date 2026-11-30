-- Prove2me | Theorems.hex_35.hex_c5.Thm_SheetDecomposition_One_isHolTo_mono
-- name    : SheetDecomposition.One.isHolTo_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T15:10:53.748469+00:00
-- url     : https://prove2.me/theorems/35c5ede5-139e-5f91-be08-19317d1ab3f6
-- title:
--   One: is Hol To mono
-- statement:
--   The One construction uses the is Hol To mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/OnePieceA.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/VolumeEquality/OnePieceA.lean#L11-L18

import Definitions.hex_1e.hex_29.Def_Development_WeilBound_CoreStatements_VolumeEquality_HolNull
import Definitions.hex_db.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GagaLineGeneratorEmbedding
import Definitions.hex_ed.hex_3c.Def_Development_WeilBound_CoreStatements_VolumeEquality_OnePieceA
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
noncomputable section
open SheetDecomposition SheetDecomposition.One
open AlgebraicGeometry CategoryTheory Filter Topology Metric
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.TB.ValAt GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat

theorem SheetDecomposition.One.isHolTo_mono {X : Scheme.{0}} {n : ℕ} {B T : Set (Fin n → ℂ)} {y : (Fin n → ℂ) → (Sp ℂ ⟶ X)}
    (hy : IsHolTo B y) (hT : IsOpen T) (h : T ⊆ B) : IsHolTo T y := by sorry
