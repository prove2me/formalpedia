-- Prove2me | solution 1 for GlobalTheory.T.hermitian_lattice_base_change
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:43:43.923442+00:00
-- url     : https://prove2.me/submissions/feec7bf2-d006-4f43-b804-3df3932b54b5

import Mathlib
import Definitions.hex_a7.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChange
import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_ff.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianLatticeBaseChangeStatement
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_da.hex_ff.Thm_GlobalTheory_LatExt_ext_deg_rank_line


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
theorem _root_.solution : ∀ (K K' : Type) [Field K] [NumberField K] [Field K'] [NumberField K'] [Algebra K K'] (m : ℕ) (h : HermFam K (Fin m → K)) (L : Submodule (𝓞 K) (Fin m → K)), L.FG → (∃ h' : HermFam K' (Fin m → K'), IsBC h h') ∧ (Full L → Full (latBC K' L)) ∧ ∀ h' : HermFam K' (Fin m → K'), IsBC h h' → deg h' (latBC K' L) = deg h L ∧ latRank K' (latBC K' L) = latRank K L ∧ ∀ x : Fin m → K, latBC K' (lineLat L x) = lineLat (latBC K' L) (fun i => algebraMap K K' (x i)) := by
  first | exact @GlobalTheory.LatExt.ext_deg_rank_line | exact GlobalTheory.LatExt.ext_deg_rank_line | (intros; apply GlobalTheory.LatExt.ext_deg_rank_line <;> assumption)
end _root_.GlobalTheory.T
