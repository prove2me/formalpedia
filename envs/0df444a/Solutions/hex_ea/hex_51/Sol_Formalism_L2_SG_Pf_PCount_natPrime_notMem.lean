-- Prove2me | solution 1 for Formalism.L2.SG.Pf.PCount.natPrime_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:36:39.845072+00:00
-- url     : https://prove2.me/submissions/0317099d-495a-4e70-bcc2-8d2745d714f8

import Definitions.hex_38.hex_5a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PartnerCountP
import Definitions.hex_3c.hex_69.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_PcIntGen
import Definitions.hex_79.hex_c8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZzPlusSecondProjection
import Theorems.hex_78.hex_86.Thm_Formalism_MainNotions_BridgeLemma_GeoDec_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PCount
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut
  Formalism.L2.SG.LsDatumB
open Classical ValuativeRel
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.TermLoc
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7}
namespace Formalism.L2.SG.Pf.PCount
theorem _root_.solution (p : PlF D) {l : ℕ} (hl : l.Prime) (hne : l ≠ Loc.resChar p) :
    ((l : ℤ) : 𝓞 D.host.F) ∉ p.asIdeal := by
  intro h
  haveI := p.isPrime
  have h0 : ((l : ℕ) : 𝓞 D.host.F ⧸ p.asIdeal) = 0 := by
    rw [← map_natCast (Ideal.Quotient.mk p.asIdeal), Ideal.Quotient.eq_zero_iff_mem]; exact_mod_cast h
  have hd := ringChar.dvd h0
  rcases hl.eq_one_or_self_of_dvd _ hd with h1 | h1
  · exact CharP.ringChar_ne_one h1
  · exact hne (by unfold Loc.resChar; exact h1.symm)
end Formalism.L2.SG.Pf.PCount
