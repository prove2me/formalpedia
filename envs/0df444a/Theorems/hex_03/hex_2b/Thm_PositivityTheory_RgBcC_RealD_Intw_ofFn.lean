-- Prove2me | Theorems.hex_03.hex_2b.Thm_PositivityTheory_RgBcC_RealD_Intw_ofFn
-- name    : PositivityTheory.RgBcC.RealD.Intw.ofFn
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:14:03.681117+00:00
-- url     : https://prove2.me/theorems/032b3eee-eea8-5de1-843d-bf74d4ed2bbd
-- title:
--   Intw: of Fn
-- statement:
--   The Intw construction uses the of Fn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/FirstSubSecondLeviFamily.lean#L62-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/FirstSubSecondLeviFamily.lean#L62-L65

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

theorem PositivityTheory.RgBcC.RealD.Intw.ofFn {t : ℕ} {f : Fin t → Module.End ℂ V} {g : Fin t → Module.End ℂ W} (h : ∀ i, Intw π (f i) (g i)) :
    Intw π (List.ofFn f).prod (List.ofFn g).prod := by sorry
