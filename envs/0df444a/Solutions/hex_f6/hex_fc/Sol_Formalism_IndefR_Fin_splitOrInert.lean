-- Prove2me | solution 1 for Formalism.IndefR.Fin.splitOrInert
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T01:27:26.22856+00:00
-- url     : https://prove2.me/submissions/90175ef5-f6e5-4440-bb83-209425e85fb8

import Definitions.hex_2c.hex_cb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitInt
import Definitions.hex_23.hex_32.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SbHalfHalfInd
import Definitions.hex_af.hex_d5.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitOrInertP
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_90.hex_9d.Thm_Formalism_IndefR_Fin_phiE_orth
import Theorems.hex_bb.hex_5e.Thm_Formalism_IndefR_Fin_plOf_split
import Theorems.hex_a3.hex_3f.Thm_Formalism_IndefR_Fin_placeIdem_eq
import Theorems.hex_11.hex_6d.Thm_Formalism_IndefR_Fin_split_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Polynomial
open scoped TensorProduct
set_option synthInstance.maxHeartbeats 160000
open Formalism Formalism.IndefR Formalism.IndefR.Fin
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.Datum
set_option maxHeartbeats 800000
namespace Formalism.IndefR.Fin
theorem _root_.solution (D : D7) : LevelGroupLemmas.SplitOrInert D := by
  intro v ε hε
  by_cases h : ∃ e : AE D, IsSplitIdem D e ∧ e * algebraMap (AF D.host.F) (AE D) ε ≠ 0
  · left
    obtain ⟨e, ⟨h1, h2, w, ε', hpl, hs⟩, hne⟩ := h
    rw [placeIdem_eq hpl] at hs
    change e + cA D e = phiE w 1 at hs
    rw [placeIdem_eq hε] at hne
    change e * phiE v 1 ≠ 0 at hne
    have heps : e * phiE w 1 = e := by rw [← hs, mul_add, h1, h2, add_zero]
    have hwv : w = v := by
      by_contra hwv
      apply hne
      rw [← heps, mul_assoc, phiE_orth hwv, mul_zero]
    subst hwv
    obtain ⟨s, ι, hss, hι⟩ := split_emb h1 h2 hs
    refine ⟨plOf ι, ?_, plOf_split ι s hss hι⟩
    have hle : w.asIdeal ≤ (belowPl (plOf ι)).asIdeal := fun f hf => algebraMap_mem_valIdeal ι hf
    exact (w.isMaximal.eq_of_le (belowPl (plOf ι)).isPrime.ne_top hle).symm
  · right
    intro e he
    by_contra hne
    exact h ⟨e, he, hne⟩
end Formalism.IndefR.Fin
