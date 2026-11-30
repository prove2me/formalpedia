-- Prove2me | solution 1 for UpperTheory.GalC.Gen.buDefQ_eta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:34:41.938778+00:00
-- url     : https://prove2.me/submissions/64da712f-b31d-455f-8a6b-1d6d68e82616

import Definitions.hex_73.hex_75.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_NStageTrivialCharacterCoeffEqAlt
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_b0.hex_61.Def_Formalism_SharpRestriction_LevelLetterCocycles_TwGood
import Definitions.hex_ef.hex_ee.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_HeckeGaloisCriteria_BuDefQEta

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.GalC UpperTheory.GalC.Gen
open Formalism.BasicNotions Formalism.MainNotions NumberField
open GlobalTheory.HeightCounting
variable {D : D7} (Λ : Raw D)
set_option maxHeartbeats 1600000
set_option smartUnfolding false
namespace UpperTheory.GalC.Gen
theorem _root_.solution (h : Rows.BuDefQ D.what₂) : Rows.BuDefQ (rowsEta D.what₂ Λ.η Λ.hη) := by
  have e : (rowsEta D.what₂ Λ.η Λ.hη).sec D.what₂.mu0 = D.what₂.sec D.what₂.mu0 := by
    first
      | rfl
      | with_unfolding_all rfl
  intro u φ x
  have := h u φ x
  rw [← e] at this
  exact this
end UpperTheory.GalC.Gen
