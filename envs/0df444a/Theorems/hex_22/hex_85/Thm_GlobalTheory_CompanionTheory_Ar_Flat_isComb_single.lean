-- Prove2me | Theorems.hex_22.hex_85.Thm_GlobalTheory_CompanionTheory_Ar_Flat_isComb_single
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.isComb_single
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:52:06.398133+00:00
-- url     : https://prove2.me/theorems/2285d91c-6de7-44aa-a6f6-6e16b33e72e3
-- title:
--   Flat: is Comb single
-- statement:
--   The Flat construction uses the is Comb single property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatGenFrameComplexCompat.lean#L51-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatGenFrameComplexCompat.lean#L51-L65

import Mathlib
import Definitions.hex_11.hex_21.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsConstMul
import Definitions.hex_fe.hex_12.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FixedByAutomorphismsMemFieldStatement
import Definitions.hex_29.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FramedPointDescendsStatement
import Definitions.hex_9d.hex_62.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatGenFrameIndependentStatement
import Definitions.hex_09.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlatGenFrameComplexCompat
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Fl
variable {S : Scheme.{0}} {R : Type} [CommRing R]

theorem GlobalTheory.CompanionTheory.Ar.Flat.isComb_single {G : Over S} [GrpObj G] {x : Sp R ⟶ S} {n : ℕ} (w : Fin n → (epsAt x ⟶ G))
    (hw : ∀ i, GlobalTheory.CompanionTheory.Ar.IsTanAt G x (w i)) (j : Fin n) : GlobalTheory.CompanionTheory.Ar.Fl.IsComb (Pi.single j 1) w (w j) := by sorry
