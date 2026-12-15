-- Prove2me | solution 1 for CatalyticLib.inCLP_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-15T16:44:08.214278+00:00
-- url     : https://prove2.me/submissions/3488fc89-010c-4476-bf52-5c94062e7b36

import Mathlib
import Definitions.hex_66.hex_3f.Def_CMatch_IF
import Definitions.hex_bf.hex_73.Def_CatalyticMatching_General_Machine
import Definitions.hex_4f.hex_36.Def_CatalyticMatching_General_CatalyticSpace
import Definitions.hex_95.hex_d5.Def_CatalyticNC2_Evaluates
import Definitions.hex_93.hex_f2.Def_CatalyticLib_Reduction

namespace CLPMono
end CLPMono

theorem solution (D D' : List Bool → Prop) (Rel Rel' : List Bool → List Bool → Prop)
    (hD : ∀ x, D' x → D x) (hRel : ∀ x, D' x → ∀ out, Rel x out → Rel' x out)
    (h : CatalyticMatching.General.InCLP D Rel) :
    CatalyticMatching.General.InCLP D' Rel' := by
  obtain ⟨M, C, k, p, hC, hM⟩ := h
  refine ⟨M, C, k, p, hC, ?_⟩
  intro x hx τ hτ
  obtain ⟨t, ht, cfg, hrun, hst, hcat, hrel, hwb⟩ := hM x (hD x hx) τ hτ
  exact ⟨t, ht, cfg, hrun, hst, hcat, hRel x hx _ hrel, hwb⟩
