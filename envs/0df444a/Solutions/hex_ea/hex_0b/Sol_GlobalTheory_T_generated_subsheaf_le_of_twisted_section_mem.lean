-- Prove2me | solution 1 for GlobalTheory.T.generated_subsheaf_le_of_twisted_section_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-05T23:25:27.776033+00:00
-- url     : https://prove2.me/submissions/08bb09db-4321-4226-9534-6f2d0e6c5f61

import Mathlib
import Definitions.hex_ba.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafLeOfTwistedSectionMem
import Mathlib
import Definitions.hex_48.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GenHom
import Definitions.hex_b7.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeneratedSubsheafLeOfTwistedSectionMemStatement
import Theorems.hex_4c.hex_8a.Thm_GlobalTheory_CompanionTheory_GE_TwGen_genSub_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.TwGen
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {X : Scheme.{0}} {H : ReciprocityTheory.ChartRestriction.G.Semi.LB X} (hH : H.IsLB) {P : X.Modules} (S : Subobject P) (n : ℤ) (b : Γ(GlobalTheory.twistZ P H n, ⊤)), b ∈ twSecs H n S → genSub hH n b ≤ S := by
  first | exact @GlobalTheory.CompanionTheory.GE.TwGen.genSub_le | exact GlobalTheory.CompanionTheory.GE.TwGen.genSub_le | (intros; apply GlobalTheory.CompanionTheory.GE.TwGen.genSub_le <;> assumption)
end _root_.GlobalTheory.T
