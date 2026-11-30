-- Prove2me | Theorems.hex_05.hex_d1.Thm_GlobalTheory_CompanionTheory_Ar_LieVB_exists_isCoord
-- name    : GlobalTheory.CompanionTheory.Ar.LieVB.exists_isCoord
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:07:32.194074+00:00
-- url     : https://prove2.me/theorems/05d11cef-c196-4a32-b4e8-3e7601da7191
-- title:
--   Lie VB: exists is Coord
-- statement:
--   The Lie VB construction uses the exists is Coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieLatticeVectorBundleOfSmooth.lean#L22-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LieLatticeVectorBundleOfSmooth.lean#L22-L65

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_73.hex_42.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapFromSpecStalk
import Definitions.hex_bd.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsVBOnDualAndBidual
import Definitions.hex_dc.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeVectorBundleOfSmooth
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LieVB
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {g : ℕ}

theorem GlobalTheory.CompanionTheory.Ar.LieVB.exists_isCoord (c : Module.Basis (Fin g) B Ω[B⁄A]) :
    ∃ (d : Fin g → Derivation A B B) (w : Fin g → B →₀ B), IsCoord d w := by sorry
