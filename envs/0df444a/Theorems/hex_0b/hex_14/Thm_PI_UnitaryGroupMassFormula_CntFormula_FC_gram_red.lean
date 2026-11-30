-- Prove2me | Theorems.hex_0b.hex_14.Thm_PI_UnitaryGroupMassFormula_CntFormula_FC_gram_red
-- name    : PI.UnitaryGroupMassFormula.CntFormula.FC.gram_red
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T13:03:50.774513+00:00
-- url     : https://prove2.me/theorems/0b14c9dd-537e-5c5e-958a-af962cc62898
-- title:
--   FC: gram red
-- statement:
--   The FC construction uses the gram red property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GramCondIff.lean#L46-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/CountingFormula/GramCondIff.lean#L46-L65

import Mathlib
import Definitions.hex_22.hex_ae.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_IndepOf
import Definitions.hex_28.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_GramCondIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula
open Formalism.MainNotions.S ValuativeRel
open Classical
open PI.UnitaryGroupMassFormula.CntFormula.FC
variable {F E : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Loc.Model F E}
  {V : Type} [AddCommGroup V] [Module E V]
variable {ϖ : 𝒪[F]} {k : Type} [Field k] {r : M.L.O →+* k} {n : ℕ} {b : Fin n → V}
  {Λ : Submodule M.L.O V}

theorem PI.UnitaryGroupMassFormula.CntFormula.FC.gram_red (hR : RedData ϖ k r n b Λ) (H : Loc.HermSp M V) (hint : ∀ i j, H.h (b i) (b j) ∈ M.L.O)
    (q : ℕ) (rfrob : ∀ x y : M.L.O, (y : E) = M.L.cj x → r y = r x ^ q)
    {x y : V} (hx : x ∈ Λ) (hy : y ∈ Λ) :
    r ⟨H.h x y, (gram_mem hR H hint hx hy).2⟩ =
      ∑ i, ∑ j, red hR x i * Ph r H b hint i j * red hR y j ^ q := by sorry
