-- Prove2me | solution 1 for GlobalTheory.LocGL.ProjLine.isSocle_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:55:39.781528+00:00
-- url     : https://prove2.me/submissions/5644c023-6d35-49ff-ab76-221ef21f6f06

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_33.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InductionContragredient
import Definitions.hex_0a.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqSumBallFn
import Definitions.hex_83.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnSubMemOfRadial
import Definitions.hex_ca.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BallFnMemAndOneMemOfSubMem
import Definitions.hex_01.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NonemptyEquivContraOfChar
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix Topology
open scoped OnePoint
open GlobalTheory GlobalTheory.LocGL
open GlobalTheory.LocGL.ProjLine
variable {G V W X : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [AddCommGroup X]
  [Module ℂ X] {σ : Representation ℂ G W} {π : Representation ℂ G V}
namespace GlobalTheory.LocGL.ProjLine
theorem _root_.solution (hσ : σ.IsIrreducible) (f : σ.IntertwiningMap π) (hf : Function.Injective f) (h0 : f.range ≠ ⊤)
    (h : ∀ S : Subrepresentation π, S ≤ f.range ∨ S = ⊤) : IsSocle σ π := by
  have ha := isAtom_range hσ f hf
  refine ⟨hσ, f, hf, fun S hS => (h S).elim (fun e => (ha.le_iff.1 e).resolve_left hS.1) fun e => ?_⟩
  exact absurd (hS.2 _ (e ▸ lt_top_iff_ne_top.2 h0)) ha.1
end GlobalTheory.LocGL.ProjLine
