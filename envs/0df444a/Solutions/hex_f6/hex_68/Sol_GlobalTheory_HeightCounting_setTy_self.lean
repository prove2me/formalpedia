-- Prove2me | solution 1 for GlobalTheory.HeightCounting.setTy_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T12:20:41.878343+00:00
-- url     : https://prove2.me/submissions/e9dd3eec-2e5c-47f8-abbe-5555366e4b4a

import Mathlib
import Definitions.hex_d8.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlocksUnique
import Definitions.hex_b2.hex_56.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SpecialNotMono0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial Formalism.L2.Host GlobalTheory.WeilDeligne
namespace GlobalTheory.HeightCounting
theorem _root_.solution (D : D7) (hE : IsEmpty D.nd.Loc) : setTy D hE D.ntypes D.nStage_trivialCharacter_compat D.nStage_trivialCharacter_coeff_eq = D := rfl
end GlobalTheory.HeightCounting
