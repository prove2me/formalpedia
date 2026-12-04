-- Prove2me | Theorems.hex_0d.hex_e5.Thm_GlobalTheory_ChiGrid_mem_congLev
-- name    : GlobalTheory.ChiGrid.mem_congLev
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:43:03.401156+00:00
-- url     : https://prove2.me/theorems/0de5c346-800a-5a0d-b8cf-8dcd3ab65911
-- title:
--   Chi Grid: mem cong Lev
-- statement:
--   The Chi Grid construction uses the mem cong Lev property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CmHostImaginaryGeneratorNeZero.lean#L248-L250
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/CmHostImaginaryGeneratorNeZero.lean#L248-L250

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_38.hex_1d.Def_Formalism_LocalToGlobal_BesselHermitianTheta_AllTied
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_a7.hex_29.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CmHostImaginaryGeneratorNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Links
open IsDedekindDomain NumberField Matrix
open scoped TensorProduct nonZeroDivisors Pointwise
open GlobalTheory GlobalTheory.ChiGrid
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
open Formalism.L2.Herm Formalism.L2.DIV
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [StarRing E] [Algebra F E] {n : ℕ}
variable {hc : CMData F E} {J : Matrix (Fin n) (Fin n) E} {Λ : Submodule (𝓞 E) (Fin n → E)}

theorem GlobalTheory.ChiGrid.mem_congLev {𝔪 : Ideal (𝓞 E)} {g : GL (Fin n) (E ⊗[F] Formalism.L2.Herm.Af F)} : g ∈ congLev hc J Λ 𝔪 ↔
    g ∈ UA hc J ∧ g ∈ Formalism.UG.stabGL (hatL (F := F) Λ) ∧
    ∀ x ∈ hatL (F := F) Λ, g.1 *ᵥ x - x ∈ hatL (F := F) (𝔪 • Λ) := by sorry
