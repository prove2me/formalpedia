-- Prove2me | Theorems.hex_02.hex_01.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HolomorphicParabolicSmoothFunctions_mem_mult
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicParabolicSmoothFunctions.mem_mult
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T05:50:05.643158+00:00
-- url     : https://prove2.me/theorems/0201e9cc-e76d-5e78-ae4d-a0f10aac4893
-- title:
--   Holomorphic Parabolic Smooth Functions: mem mult
-- statement:
--   The Holomorphic Parabolic Smooth Functions construction uses the mem mult property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/UniformModerateGrowthLevel.lean#L73-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/TwistedDiscreteSeries/UniformModerateGrowthLevel.lean#L73-L74

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_c1.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_UniformModerateGrowthLevel
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Matrix
open Formalism.L2.Theta Formalism.IndefR.Mult Formalism.IndefR.Links
open scoped TensorProduct ContDiff
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicParabolicSmoothFunctions
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {W : HSp D} {S : D.what₂.Tau → SPar}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ))

theorem GlobalTheory.IndefiniteRowSideFullHecke.HolomorphicParabolicSmoothFunctions.mem_mult {M : DSModel W S} {J : Set (GA D W)} {χ : GA D W → ℂ} {T : MMap M} (h : IsMultMap θ M J χ T) :
    T ∈ Mult θ M J χ := by sorry
