-- Prove2me | Theorems.hex_2b.hex_08.Thm_P2M_GlobalTheory_CompanionTheory_HopfC_Wedge_form__Multi_344f35d4e249
-- name    : P2M_GlobalTheory_CompanionTheory_HopfC_Wedge_form__Multi_344f35d4e249
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:08:08.704762+00:00
-- url     : https://prove2.me/theorems/2b08e2ed-d34f-5180-8361-03174c35c22f
-- title:
--   P2 M Global Theory Companion Theory Hopf C Wedge form  Multi 344f35d4e249: P2 M Global Theory Companion Theory Hopf C Wedge form  Multi 344f35d4e249
-- statement:
--   The P2 M Global Theory Companion Theory Hopf C Wedge form  Multi 344f35d4e249 construction uses the P2 M Global Theory Companion Theory Hopf C Wedge form  Multi 344f35d4e249 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionLoweringDerivationFormula.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ContractionLoweringDerivationFormula.lean#L19-L22

import Mathlib
import Definitions.hex_cd.hex_18.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_Cup1CoboundaryMemBoundaries
import Definitions.hex_f8.hex_4c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContractionLoweringDerivationFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TensorProduct Opposite MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR MainStatements.Hodge GlobalTheory.CompanionTheory.HopfC
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HopfC GlobalTheory.CompanionTheory.HopfC.Wedge
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]

theorem P2M_GlobalTheory_CompanionTheory_HopfC_Wedge_form__Multi_344f35d4e249 (l l' : Module.Dual R V) (v : Fin 2 → V) :
    form l l' (exteriorPower.ιMulti R 2 v) = l (v 0) * l' (v 1) - l' (v 0) * l (v 1) := by sorry

alias «GlobalTheory».«CompanionTheory».«HopfC».«Wedge».«form_ιMulti» := P2M_GlobalTheory_CompanionTheory_HopfC_Wedge_form__Multi_344f35d4e249
