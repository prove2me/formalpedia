-- Prove2me | solution 1 for Formalism.MainNotions.N.Ln34.ramification_quotient_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T10:09:09.613605+00:00
-- url     : https://prove2.me/submissions/d7be71f7-8234-4d03-b65e-7954c7509dff

import Definitions.hex_4e.hex_f4.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfDict
import Definitions.hex_92.hex_80.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_GradNPfB
import Definitions.hex_6a.hex_e5.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_DvdCondition
import Definitions.hex_e1.hex_10.Def_Formalism_SharpRestriction_LevelLetterCocycles_DvrLatticeRank_FramePfHyp
import Theorems.hex_94.hex_72.Thm_Formalism_MainNotions_N_Ln34_DvdPf_dvdCondition


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.Ln34
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Module Formalism.MainNotions.ElementDenominator Formalism.MainNotions.ElementDenominator.CongruenceModules
namespace Formalism.MainNotions.N.Ln34
theorem _root_.solution (l : ℕ) [hpf : Fact l.Prime] (hl : l ≠ 2) (K LL : FinExt l) (hG : Good K 1 LL) :
    1 ≤ sK l K := by
  have hd : eK K ∣ l - 1 := Formalism.MainNotions.N.Ln34.DvdPf.dvdCondition l hl K LL hG
  have hl1 : 0 < l - 1 := by have := hpf.out.two_le; omega
  have he0 : 0 < eK K := Nat.pos_of_dvd_of_pos hd hl1
  exact (Nat.one_le_div_iff he0).mpr (Nat.le_of_dvd hl1 hd)
end Formalism.MainNotions.N.Ln34
