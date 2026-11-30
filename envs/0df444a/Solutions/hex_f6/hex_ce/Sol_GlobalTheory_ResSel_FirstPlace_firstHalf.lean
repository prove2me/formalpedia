-- Prove2me | solution 1 for GlobalTheory.ResSel.FirstPlace.firstHalf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:35:06.110172+00:00
-- url     : https://prove2.me/submissions/223cfad5-1648-49ad-8cab-7c0b4ec002f6

import Mathlib
import Definitions.hex_27.hex_52.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_H1MapSubgroup
import Definitions.hex_ce.hex_15.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsDualDualRep
import Theorems.hex_fb.hex_92.Thm_GlobalTheory_ResSel_mod_l_eq_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.BlochKatoReduction Formalism.MainNotions.BlochKatoReduction.Gen GlobalTheory.TwSys GlobalTheory.SelFun
open GlobalTheory GlobalTheory.ResSel
variable {D : Formalism.BasicNotions.D7} {N : NData D.R D.host D.what₂} {X : NTw D.R D.host D.what₂ D.LL0 N} (bkP : BKPh X)
  (i : X.Tw) (s : X.Sig i)
namespace GlobalTheory.ResSel
namespace FirstPlace
theorem _root_.solution (h : FirstPlace i s) : FirstHalf i s := by
  intro M R P d φ φ' hM hP Λ _ _ _ _ κ hκ hκ' B _ _ _ _ hB ρ hρ a v hv
  obtain ⟨hA, ⟨z, L, hz, hL, hS⟩, -⟩ := hP
  refine h (P (.inl a)) z L hz hL (fun w hw => ?_) (hS.1 a) Λ κ hκ hκ' B hB ρ hρ v hv
  obtain ⟨-, -, -, h0, -, hn⟩ := hA.1 _ w hw
  exact ⟨h0, mod_l_eq_one i hM hn⟩
end FirstPlace
end GlobalTheory.ResSel
