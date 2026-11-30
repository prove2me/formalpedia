-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.CyclotomicLifting.cyclotomic_degree_max_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:50:48.721245+00:00
-- url     : https://prove2.me/submissions/510bf786-4c95-4457-bc37-700a476a828c

import Definitions.hex_3d.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalFormOfThreeInputs
import Definitions.hex_dd.hex_13.Def_Formalism_SharpRestriction_LevelLetterCocycles_FinrankMaxUnramifiedSubfieldPadicFinExtPos
import Definitions.hex_ce.hex_87.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_LiftPfA
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_fb.hex_d6.Thm_Formalism_MainNotions_N_PreambleDegrees_finrank_Ks
import Theorems.hex_71.hex_ae.Thm_Formalism_MainNotions_N_PreambleDegrees_finrank_maxUnramifiedSubfield_padicFinExt_pos


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34 Formalism.MainNotions.N.Ln34.CyclotomicLifting
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module
variable {l : ℕ} [Fact l.Prime]
namespace Formalism.MainNotions.N.Ln34.CyclotomicLifting
theorem _root_.solution (K : FinExt l) : (K0 K).relfinrank (Ks K 1) = l - 1 := by
  have hp : 0 < finrank ℚ_[l] ↥(K0 K) := Formalism.MainNotions.N.PreambleDegrees.finrank_maxUnramifiedSubfield_padicFinExt_pos K
  have h1 := IntermediateField.finrank_bot_mul_relfinrank (le_sup_left : K0 K ≤ Ks K 1)
  have h2 := Formalism.MainNotions.N.PreambleDegrees.finrank_Ks K one_pos
  rw [Nat.sub_self, pow_zero, one_mul] at h2
  exact Nat.eq_of_mul_eq_mul_left hp (h1.trans h2)
end Formalism.MainNotions.N.Ln34.CyclotomicLifting
