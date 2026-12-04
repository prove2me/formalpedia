-- Prove2me | solution 1 for GlobalTheory.T.hermitian_family_conj_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T20:40:29.424319+00:00
-- url     : https://prove2.me/submissions/372eedbb-4bc7-44a3-97f5-533c45da87ef

import Mathlib
import Definitions.hex_89.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFamilyConjInvariant
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_96.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianFamilyConjInvariantStatement
import Theorems.hex_17.hex_da.Thm_GlobalTheory_LieHt_SemiFibConj_conjInv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (F : SemiFib K) (h : HermFam K (Fin F.P₀.g → K)), F.IsHerm h → GlobalTheory.Published.ConjInv h := by
  first | exact @GlobalTheory.LieHt.SemiFibConj.conjInv | exact GlobalTheory.LieHt.SemiFibConj.conjInv | (intros; apply GlobalTheory.LieHt.SemiFibConj.conjInv <;> assumption)
end _root_.GlobalTheory.T
