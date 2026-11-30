-- Prove2me | Theorems.hex_24.hex_36.Thm_PositivityTheory_RgBcC_RealD_Intw_listMap
-- name    : PositivityTheory.RgBcC.RealD.Intw.listMap
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:13:53.398199+00:00
-- url     : https://prove2.me/theorems/243698a1-0f8c-5382-8e4e-fae86896153f
-- title:
--   Intw: list Map
-- statement:
--   The Intw construction uses the list Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/FirstSubSecondLeviFamily.lean#L56-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/FirstSubSecondLeviFamily.lean#L56-L60

import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_6e.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_FirstSubSecondLeviFamily
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] (π : V →ₗ[ℂ] W)
variable {π}

theorem PositivityTheory.RgBcC.RealD.Intw.listMap {ι : Type*} (l : List ι) {f : ι → Module.End ℂ V} {g : ι → Module.End ℂ W}
    (h : ∀ i, Intw π (f i) (g i)) : Intw π (l.map f).prod (l.map g).prod := by sorry
