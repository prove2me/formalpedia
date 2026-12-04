-- Prove2me | solution 1 for Formalism.IndefR.Links.exists_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:43:45.392143+00:00
-- url     : https://prove2.me/submissions/af20ca88-b70c-441e-a736-f6d8cc1a4f58

import Definitions.hex_0a.hex_e4.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksLemmas
import Definitions.hex_cb.hex_aa.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksStage
import Definitions.hex_1a.hex_5f.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksExist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues Polynomial
open scoped TensorProduct InnerProductSpace
open Formalism Formalism.IndefR Formalism.IndefR.Links
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx Formalism.IndefR.WeilFull Formalism.IndefR.Fin
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {F : Face D A}
namespace Formalism.IndefR.Links
theorem _root_.solution {p : ℝ → Prop} (hu : ∀ l l', p l → p l' → l = l') (d : ℝ) : ∃ x, (∀ l, p l → x = l) ∧ ((∀ l, ¬ p l) → x = d) := by
  by_cases h : ∃ l, p l
  · obtain ⟨l, hl⟩ := h
    exact ⟨l, fun l' hl' => hu _ _ hl hl', fun hn => absurd hl (hn l)⟩
  · exact ⟨d, fun l hl => absurd ⟨l, hl⟩ h, fun _ => rfl⟩
end Formalism.IndefR.Links
