-- Prove2me | Theorems.hex_1a.hex_64.Thm_GlobalTheory_CompanionTheory_Ar_Flat_epsMul_one_eq
-- name    : GlobalTheory.CompanionTheory.Ar.Flat.epsMul_one_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T11:47:30.488018+00:00
-- url     : https://prove2.me/theorems/1a64eaca-d93a-4067-a58e-3b1743f6c7a0
-- title:
--   Flat: eps Mul one eq
-- statement:
--   The Flat construction uses the eps Mul one eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatGenFrameComplexCompat.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/FlatGenFrameComplexCompat.lean#L24-L27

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

theorem GlobalTheory.CompanionTheory.Ar.Flat.epsMul_one_eq : GlobalTheory.CompanionTheory.Ar.epsMul (1 : R) = RingHom.id (DualNumber R) := by sorry
