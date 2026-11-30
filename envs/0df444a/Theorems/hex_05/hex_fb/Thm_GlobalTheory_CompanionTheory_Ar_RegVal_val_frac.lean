-- Prove2me | Theorems.hex_05.hex_fb.Thm_GlobalTheory_CompanionTheory_Ar_RegVal_val_frac
-- name    : GlobalTheory.CompanionTheory.Ar.RegVal.val_frac
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:14:22.95378+00:00
-- url     : https://prove2.me/theorems/05fb393d-7b18-463a-b6cd-80e42abce7b8
-- title:
--   Reg Val: val frac
-- statement:
--   The Reg Val construction uses the val frac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SubringCoordsComplexValue.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/SubringCoordsComplexValue.lean#L93-L95

import Mathlib
import Definitions.hex_07.hex_28.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_HodgeIPIffHodgeFormConj
import Definitions.hex_e0.hex_9f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SubringCoordsComplexValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RegVal
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω Ω' : Type} [Field Ω] [Field Ω']
variable {i : Ω →+* Ω'} {W : Subring Ω'} {φ : W →+* ℂ} {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {z : Spec (CommRingCat.of ℂ) ⟶ X}

theorem GlobalTheory.CompanionTheory.Ar.RegVal.val_frac {S T : Type} [CommRing S] [CommRing T] (f : S →+* T) {s g n : S} {m : ℕ} (e : s * g ^ m = n) :
    f s * f g ^ m = f n := by sorry
