-- Prove2me | Theorems.hex_20.hex_a7.Thm_UpperTheory_functional_vanishes_invariant
-- name    : UpperTheory.functional_vanishes_invariant
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-19T00:53:21.06458+00:00
-- url     : https://prove2.me/theorems/20a77925-962a-5d24-94cf-0cbc35d90f95
-- title:
--   Upper Theory: functional vanishes invariant
-- statement:
--   The Upper Theory construction uses the functional vanishes invariant property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/FunctionalVanishesInvariant.lean#L14-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/FunctionalVanishesInvariant.lean#L14-L41

import Definitions.hex_9d.hex_b7.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CapRDefs
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_f3.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentreDerivativeLieAction
import Definitions.hex_aa.hex_5b.Def_Development_AutomorphicArithmetic_WhittakerHecke_FunctionalVanishesInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace UpperTheory.ConvolutionTheory.BW

theorem UpperTheory.functional_vanishes_invariant :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (r : ℕ) (f : Sm E r), (∀ t g, f.1 (zt E r t * g) = f.1 g) → j0 E r f = 0 := by sorry
