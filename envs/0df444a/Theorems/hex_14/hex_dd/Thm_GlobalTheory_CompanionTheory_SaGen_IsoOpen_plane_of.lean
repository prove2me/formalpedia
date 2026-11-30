-- Prove2me | Theorems.hex_14.hex_dd.Thm_GlobalTheory_CompanionTheory_SaGen_IsoOpen_plane_of
-- name    : GlobalTheory.CompanionTheory.SaGen.IsoOpen.plane_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T22:13:04.115658+00:00
-- url     : https://prove2.me/theorems/14ddcc0e-1e98-586e-b0a3-2416b63006f7
-- title:
--   Iso Open: plane of
-- statement:
--   The Iso Open construction uses the plane of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicPlaneOpenNear.lean#L67-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsotropicPlaneOpenNear.lean#L67-L84

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_b5.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsotropicPlaneOpenNear
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.IsoOpen
variable {R : Type} [CommRing R] {M : ℕ} (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R)
variable {c Jm}

theorem GlobalTheory.CompanionTheory.SaGen.IsoOpen.plane_of (hc : ∀ t, c (c t) = t) (hJ : ∀ i j, c (Jm j i) = Jm i j) (a b : Fin M → R) (T S : R)
    (hT : c T = T) (hS : c S = S) (hSA : S * Formalism.UG.hform c Jm a a = 1)
    (hTD : T * T * (Formalism.UG.hform c Jm a a * Formalism.UG.hform c Jm b b -
      Formalism.UG.hform c Jm a b * Formalism.UG.hform c Jm b a) = -(Formalism.UG.hform c Jm a a * Formalism.UG.hform c Jm a a)) :
    ∃ (x y : R) (z : Fin M → R), Formalism.UG.hform c Jm (x • a + y • b) (x • a + y • b) = 0 ∧
      Formalism.UG.hform c Jm (x • a + y • b) z = 1 := by sorry
