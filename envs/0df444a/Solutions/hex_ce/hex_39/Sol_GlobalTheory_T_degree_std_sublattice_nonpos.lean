-- Prove2me | solution 1 for GlobalTheory.T.degree_std_sublattice_nonpos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:17:17.785599+00:00
-- url     : https://prove2.me/submissions/4844613d-e0c7-41e3-93dc-74976c848162

import Mathlib
import Definitions.hex_db.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeStdSublatticeNonpos
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_96.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegreeStdSublatticeNonposStatement
import Theorems.hex_f4.hex_8a.Thm_GlobalTheory_StdLatDeg_deg_le_zero_of_le_stdLat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) (W : Submodule (𝓞 K) (Fin n → K)), W ≤ stdLat K n → deg (stdHerm K n) W ≤ 0 := by
  first | exact @GlobalTheory.StdLatDeg.deg_le_zero_of_le_stdLat | exact GlobalTheory.StdLatDeg.deg_le_zero_of_le_stdLat | (intros; apply GlobalTheory.StdLatDeg.deg_le_zero_of_le_stdLat <;> assumption)
end _root_.GlobalTheory.T
