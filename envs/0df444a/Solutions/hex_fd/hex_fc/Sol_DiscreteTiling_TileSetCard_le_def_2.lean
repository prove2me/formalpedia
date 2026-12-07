-- Prove2me | solution 2 for DiscreteTiling.TileSetCard.le_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:15:04.595031+00:00
-- url     : https://prove2.me/submissions/1243bbcb-daf1-4f1e-8cdd-18ca0c7913c8

module
public import Definitions.hex_cb.hex_9c.Def_AM_Mathlib_Combinatorics_Tiling_TileSet
public import Mathlib.SetTheory.Cardinal.Basic
public import Definitions.hex_81.hex_cc.Def_AM_Mathlib_Combinatorics_Tiling_TileSetCard
set_option autoImplicit false
@[expose] public section
public section
noncomputable section
open DiscreteTiling
open Function
open scoped Cardinal Pointwise
variable {G X ιₚ : Type*} [Group G] [MulAction G X]
variable {ps : Protoset G X ιₚ} {ιₜ E F : Type*}
universe u v
variable {ιᵤ ιᵤ' : Type u} [EquivLike E ιᵤ' ιᵤ] [FunLike F ιᵤ' ιᵤ] [EmbeddingLike F ιᵤ' ιᵤ]
open DiscreteTiling.TileSetCard
attribute [coe] tilesCard
theorem solution {t₁ t₂ : TileSetCard ps} : t₁ ≤ t₂ ↔ ∀ i, t₁ i ≤ t₂ i := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
