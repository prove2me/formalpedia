-- Prove2me | Theorems.hex_05.hex_a3.Thm_GlobalTheory_SepReal_ProjSm_embH_list
-- name    : GlobalTheory.SepReal.ProjSm.embH_list
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T07:51:13.226347+00:00
-- url     : https://prove2.me/theorems/05a3ccdd-e9a6-531e-a22b-c7dfa4d50f07
-- title:
--   Proj Sm: emb H list
-- statement:
--   The Proj Sm construction uses the emb H list property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProjectionSmooth.lean#L55-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ProjectionSmooth.lean#L55-L57

import Definitions.hex_f9.hex_23.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_OneMemNbh
import Definitions.hex_74.hex_b0.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__DiscreteBranchingUpq_57e5786fed140bc2
import Definitions.hex_db.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProjectionSmooth
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Ell
open scoped InnerProductSpace
open GlobalTheory.SepReal
open scoped ContDiff
noncomputable section
open GlobalTheory GlobalTheory.SepReal GlobalTheory.SepReal.ProjSm
variable {m : ℕ}

theorem GlobalTheory.SepReal.ProjSm.embH_list {n : ℕ} (e : Option (Fin n) ≃ Fin (n + 1)) : ∀ l : List (Mat n), embH e l.prod = (l.map (embH e)).prod
  := by sorry
