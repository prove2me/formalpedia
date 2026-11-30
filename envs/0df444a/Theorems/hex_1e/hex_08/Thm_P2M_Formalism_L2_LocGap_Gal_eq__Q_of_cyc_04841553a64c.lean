-- Prove2me | Theorems.hex_1e.hex_08.Thm_P2M_Formalism_L2_LocGap_Gal_eq__Q_of_cyc_04841553a64c
-- name    : P2M_Formalism_L2_LocGap_Gal_eq__Q_of_cyc_04841553a64c
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:57:29.694947+00:00
-- url     : https://prove2.me/theorems/1e08307b-060c-5403-8978-62f6eb0838de
-- title:
--   P2 M Formalism L2 Loc Gap Gal eq  Q of cyc 04841553a64c: P2 M Formalism L2 Loc Gap Gal eq  Q of cyc 04841553a64c
-- statement:
--   The P2 M Formalism L2 Loc Gap Gal eq  Q of cyc 04841553a64c construction uses the P2 M Formalism L2 Loc Gap Gal eq  Q of cyc 04841553a64c property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/AddValuationAlgebraMapPadicIntUnitEqZero.lean#L37-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/CyclotomicLocalNorms/AddValuationAlgebraMapPadicIntUnitEqZero.lean#L37-L60

import Mathlib
import Definitions.hex_dd.hex_21.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_FiniteDimensionalUnramifiedSubfield
import Definitions.hex_c9.hex_a4.Def_Formalism_LocalToGlobal_CyclotomicLocalNorms_AddValuationAlgebraMapPadicIntUnitEqZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.LocGap Formalism.L2.LocGap.Gal
open Formalism.BasicNotions Formalism.BasicNotions.Loc ReciprocityTheory.DiscreteGroups Filter Topology
open scoped Classical
variable {l : ℕ} [Fact l.Prime]

theorem P2M_Formalism_L2_LocGap_Gal_eq__Q_of_cyc_04841553a64c (χ' : GQ l →* ℚ_[l]ˣ)
    (h : ∀ (g : GQ l) (m : ℕ) (ζ : Om l), ζ ^ (l ^ m) = 1 →
      ∃ a : ℕ, ‖(χ' g : ℚ_[l]) - (a : ℚ_[l])‖ ≤ (l : ℝ) ^ (-(m : ℤ)) ∧ g ζ = ζ ^ a) :
    χ' = χQ l := by sorry

alias «Formalism».«L2».«LocGap».«Gal».«eq_χQ_of_cyc» := P2M_Formalism_L2_LocGap_Gal_eq__Q_of_cyc_04841553a64c
