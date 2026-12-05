-- Prove2me | Theorems.hex_14.hex_6b.Thm_GlobalTheory_CompanionTheory_RgEisJRat_dg_val
-- name    : GlobalTheory.CompanionTheory.RgEisJRat.dg_val
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T22:48:44.875487+00:00
-- url     : https://prove2.me/theorems/146bdbfc-2077-5a5f-b9c1-a3a53a84333c
-- title:
--   Rg Eis JRat: dg val
-- statement:
--   The Rg Eis JRat construction uses the dg val property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MapScalarVal.lean#L17-L18

import Mathlib
import Definitions.hex_f5.hex_78.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SiegelOneDescent_Descend2
import Definitions.hex_56.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapScalarVal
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
variable {R S : Type} [CommRing R] [CommRing S] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.RgEisJRat.dg_val (x : Rˣ) : ((dg ι x : GL (ι ⊕ ι) R) : Matrix (ι ⊕ ι) (ι ⊕ ι) R) =
    Matrix.diagonal (Sum.elim (fun _ => 1) fun _ => (x : R)) := by sorry
