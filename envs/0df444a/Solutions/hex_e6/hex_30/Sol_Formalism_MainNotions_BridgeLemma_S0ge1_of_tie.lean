-- Prove2me | solution 1 for Formalism.MainNotions.BridgeLemma.S0ge1_of_tie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T22:31:06.326303+00:00
-- url     : https://prove2.me/submissions/5e965179-014b-4051-af5f-8c9c8d7e1ac1

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_f3.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeGluingRadicals
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_0b.hex_26.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SplittingAdmissibleOfTermData
import Theorems.hex_97.hex_ea.Thm_Formalism_MainNotions_BridgeLemma_tie_Gval_ne
import Theorems.hex_a0.hex_46.Thm_Formalism_MainNotions_LatticeGluingRadicals_a_rankHp_k
import Theorems.hex_03.hex_06.Thm_Formalism_MainNotions_LatticeGluingRadicals_p_rankV


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.LatticeGluingRadicals NumberField Module
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : TermTie D)
namespace Formalism.MainNotions.BridgeLemma
theorem _root_.solution (X : TermTie D) : PX.FirstSumAtLeastOne D := by
  intro u u' p h1 _
  rw [X.s0_eq p]
  unfold Lat.s0
  have hr : finrank D.host.E (Hp (X.abelian₂ (D.s.pfst p)) (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p))) = D.R.k - 1 :=
    a_rankHp_k _ (X.fixed _).1 _ _ (X.fixed _).2.2.1.2 (X.lift' _).2 (tie_Gval_ne X _ h1) D.R.k (p_rankV D)
  have hle : Th (X.abelian₂ (D.s.pfst p)) (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p)) (X.fl' (D.s.psnd p)) (X.beta p) ≤
      Hp (X.abelian₂ (D.s.pfst p)) (X.fl (D.s.pfst p)) (X.fl' (D.s.pfst p)) := by
    rintro _ ⟨⟨a, b⟩, hab, rfl⟩
    exact hab.1.1.1
  have h2 := Submodule.finrank_mono hle
  have hk := D.R.m_add_three_le_k
  omega
end Formalism.MainNotions.BridgeLemma
