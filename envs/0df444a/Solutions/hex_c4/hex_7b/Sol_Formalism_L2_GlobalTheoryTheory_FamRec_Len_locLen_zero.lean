-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.FamRec.Len.locLen_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T12:44:02.785597+00:00
-- url     : https://prove2.me/submissions/fbdc15dc-9379-43e6-85cc-2e6415cbe532

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.HN Formalism.LFunctionChainParameters Formalism.HN.DualPolygon
open Formalism.L2.GlobalTheoryTheory.FamRec.Len
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
namespace Formalism.L2.GlobalTheoryTheory.FamRec.Len
theorem _root_.solution (w : Ideal R) [w.IsPrime] (A B : Submodule R V)
    (h : ∀ a ∈ A, ∃ s : R, s ∉ w ∧ s • a ∈ B) : slopeLatticeData.locLen w (A ⧸ B.comap A.subtype) = 0 := by
  refine Module.length_eq_zero_iff.2 ((IsLocalizedModule.subsingleton_iff w.primeCompl
    (LocalizedModule.mkLinearMap w.primeCompl (A ⧸ B.comap A.subtype))).2 ?_)
  intro x
  obtain ⟨a, rfl⟩ := Submodule.mkQ_surjective _ x
  obtain ⟨s, hs, hsa⟩ := h a.1 a.2
  refine ⟨s, hs, ?_⟩
  have : Submodule.Quotient.mk (p := B.comap A.subtype) (s • a) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 hsa
  exact this
end Formalism.L2.GlobalTheoryTheory.FamRec.Len
