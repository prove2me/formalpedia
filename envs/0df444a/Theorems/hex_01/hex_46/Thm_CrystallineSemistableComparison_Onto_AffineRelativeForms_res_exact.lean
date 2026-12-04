-- Prove2me | Theorems.hex_01.hex_46.Thm_CrystallineSemistableComparison_Onto_AffineRelativeForms_res_exact
-- name    : CrystallineSemistableComparison.Onto.AffineRelativeForms.res_exact
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:06:10.61315+00:00
-- url     : https://prove2.me/theorems/01460ff2-c94f-5b8e-be45-fc8fb0ca1dc8
-- title:
--   Affine Relative Forms: res exact
-- statement:
--   The Affine Relative Forms construction uses the res exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/AffRelOf.lean#L77-L87
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PadicHodgeComparison/HodgeSurjectivity/RelativeLiftCosieves/AffRelOf.lean#L77-L87

import Definitions.hex_d8.hex_5a.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_FirstChernCoboundary
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_b3.hex_40.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_RelativeLiftCosieves_AffRelOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris
universe w w' w''
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open Pb HT
open CrystallineSemistableComparison.Onto.AffineRelativeForms
variable {R : Type} [CommRing R] {C : Type 1} [Category.{0} C] (F : C ⥤ ModuleCat.{0} R)
  (U Q : ObjectProperty C)

theorem CrystallineSemistableComparison.Onto.AffineRelativeForms.res_exact (hQ : Cosieve Q) (hle : U ⊓ Q ≤ U) (ι : Cx.Hom (RC F U hQ) (CH.cx (U.ι ⋙ F)) (RingHom.id R))
    (hι : ∀ n x, ι.f n x = x.1) (n : ℕ) : Function.Exact (ι.f n) ((resU F hle).pullC n) := by sorry
