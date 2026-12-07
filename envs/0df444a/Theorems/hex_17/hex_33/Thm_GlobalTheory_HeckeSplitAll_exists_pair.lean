-- Prove2me | Theorems.hex_17.hex_33.Thm_GlobalTheory_HeckeSplitAll_exists_pair
-- name    : GlobalTheory.HeckeSplitAll.exists_pair
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-07T21:16:10.300261+00:00
-- url     : https://prove2.me/theorems/1733cd6f-be97-517d-baa7-e3c1fbaea090
-- title:
--   Hecke Split All: exists pair
-- statement:
--   The Hecke Split All construction uses the exists pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemClosureHeckeSplitCongruenceOfFinPartOne.lean#L65-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/MemClosureHeckeSplitCongruenceOfFinPartOne.lean#L65-L152

import Mathlib
import Definitions.hex_e4.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SplitLoc
import Definitions.hex_ac.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetNormOne
import Definitions.hex_62.hex_fb.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_FiniteAdeleSndAlgebraMap
import Definitions.hex_25.hex_7e.Def_Formalism_LocalToGlobal_IndefiniteReal_FinitePlaces_SplitChar
import Definitions.hex_57.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_MemClosureHeckeSplitCongruenceOfFinPartOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta IsDedekindDomain NumberField Topology Filter
open Formalism.IndefR.Fin.U1 GlobalTheory.HeckeSplitAll.Approx
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.HeckeSplitAll
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HeckeSplitAll.exists_pair (v₀ : HeightOneSpectrum (𝓞 F)) (N : ℕ) (hN : N ≠ 0) (Δ : 𝓞 F) (hΔ : (Δ : F) ≠ 0)
    (hns : ∀ α β : F, α ≠ 0 → α * α - Δ * (β * β) ≠ 0) (a b : InfiniteAdeleRing F) (ε : ℝ) (hε : 0 < ε) :
    ∃ α β : F, α ≠ 0 ∧ (∀ w : InfinitePlace F, ‖algebraMap F w.Completion α - a w‖ < ε) ∧
      (∀ w : InfinitePlace F, ‖algebraMap F w.Completion β - b w‖ < ε) ∧
      ∃ T : Finset (HeightOneSpectrum (𝓞 F)), (∀ v ∉ T, GoodAt N (Δ : F) α β v) ∧
        ∀ v ∈ T, v = v₀ ∨ ∃ s, s * s = algebraMap F (v.adicCompletion F) Δ := by sorry
