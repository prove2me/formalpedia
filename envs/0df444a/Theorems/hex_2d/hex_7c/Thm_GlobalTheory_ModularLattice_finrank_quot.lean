-- Prove2me | Theorems.hex_2d.hex_7c.Thm_GlobalTheory_ModularLattice_finrank_quot
-- name    : GlobalTheory.ModularLattice.finrank_quot
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:48:58.745318+00:00
-- url     : https://prove2.me/theorems/2d7cc2ef-912f-409a-bb46-629c65f7a109
-- title:
--   Modular Lattice: finrank quot
-- statement:
--   The Modular Lattice construction uses the finrank quot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L16-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SpanEqTopOfSmul.lean#L16-L69

import Mathlib
import Definitions.hex_4d.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvolEqOfFixed
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.ModularLattice
variable {R F V : Type*} [CommRing R] [IsDedekindDomain R] [Field F] [Algebra R F]
  [IsFractionRing R F] [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower R F V]

theorem GlobalTheory.ModularLattice.finrank_quot (M : Submodule R V) (hfg : M.FG)
    (hspan : Submodule.span F (M : Set V) = ⊤) (𝔭 : Ideal R) [h𝔭 : 𝔭.IsMaximal] :
    finrank (R ⧸ 𝔭) (M ⧸ (𝔭 • ⊤ : Submodule R M)) = finrank F V := by sorry
