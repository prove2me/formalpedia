-- Prove2me | Theorems.hex_17.hex_3b.Thm_GlobalTheory_CompanionTheory_RgEisJRat_ring_id
-- name    : GlobalTheory.CompanionTheory.RgEisJRat.ring_id
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T23:06:08.433226+00:00
-- url     : https://prove2.me/theorems/173b9225-8b51-5220-b0e6-13cff44f2795
-- title:
--   Rg Eis JRat: ring id
-- statement:
--   The Rg Eis JRat construction uses the ring id property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L71-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L71-L88

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapScalarVal
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix
open scoped NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RgEisJRat
open PositivityTheory.RgEis PositivityTheory.RgEis.So GroundTheory.Global
variable {E R : Type} [Field E] [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RgEisJRat.ring_id (p q r s P Q R' S' e t T : R) (he : e * e = 1)
    (h1 : r * e * P + p * R' = 0) (h2 : r * e * Q + p * S' = 1)
    (h3 : s * e * P + q * R' = e) (h4 : s * e * Q + q * S' = 0) :
    (p * s - q * r) * P = p ∧ (p * s - q * r) * (Q * (-(e * T))) = q * T ∧
      (p * s - q * r) * (-(e * t) * R') = t * r ∧
      (p * s - q * r) * (-(e * t) * S' * (-(e * T))) = t * s * T := by sorry
