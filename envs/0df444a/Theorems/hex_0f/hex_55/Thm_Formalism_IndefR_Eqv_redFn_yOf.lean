-- Prove2me | Theorems.hex_0f.hex_55.Thm_Formalism_IndefR_Eqv_redFn_yOf
-- name    : Formalism.IndefR.Eqv.redFn_yOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:16:29.089103+00:00
-- url     : https://prove2.me/theorems/0f5597c8-a41e-55c7-85ea-4879ff92633f
-- title:
--   Eqv: red Fn y Of
-- statement:
--   The Eqv construction uses the red Fn y Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/NatCastKPZero.lean#L230-L249
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/LevelTypeEquivalence/NatCastKPZero.lean#L230-L249

import Definitions.hex_86.hex_03.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelA
import Definitions.hex_ae.hex_f3.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_LevelASt
import Definitions.hex_1d.hex_ca.Def_Formalism_LocalToGlobal_IndefiniteReal_LevelTypeEquivalence_NatCastKPZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Matrix
open scoped TensorProduct Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Eqv
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {V : HSp D}
variable {β : GL (Fin V.rank) (Lev.EAf D)} {Λ : Submodule (𝓞 D.host.E) (Fin V.rank → D.host.E)} {N : ℕ}

theorem Formalism.IndefR.Eqv.redFn_yOf (hF : Formalism.L2.DIV.IsFrame β Λ) (g : GL (Fin V.rank) (Lev.EAf D)) (hg : Stabs Λ g) (hgi : Stabs Λ g⁻¹)
    (M : ℕ) (hM : ∀ j, ∃ z ∈ (lamAf (F := D.host.F) Λ : Set (Fin V.rank → Lev.EAf D)),
      (g.val - 1) *ᵥ (fun i => β.val i j) = (M : Lev.EAf D) • z) (PP : Formalism.L2.DIV.Pl D.host.E)
    (hP : ((M : 𝓞 D.host.E)) ∈ PP.asIdeal) : Formalism.L2.DIV.redFn β PP g = 1 := by sorry
