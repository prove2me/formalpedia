-- Prove2me | solution 1 for UpperTheory.TNZ.step_detVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T13:45:29.241861+00:00
-- url     : https://prove2.me/submissions/bbe38b55-d275-42ab-b463-472d0293c5b4

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_fa.hex_8d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_DeterminantVector
import Theorems.hex_58.hex_89.Thm_UpperTheory_TNZ_DeterminantVector_hasDetVec_twist
import Theorems.hex_91.hex_d4.Thm_UpperTheory_TNZ_DeterminantVector_isSpherical_twist
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
namespace UpperTheory.TNZ
theorem _root_.solution : DeterminantVectorProp := by
  intro k _ _ _ _ N V _ _ ρ η
  exact ⟨DeterminantVector.hasDetVec_twist ρ η, DeterminantVector.isSpherical_twist ρ η⟩
end UpperTheory.TNZ
