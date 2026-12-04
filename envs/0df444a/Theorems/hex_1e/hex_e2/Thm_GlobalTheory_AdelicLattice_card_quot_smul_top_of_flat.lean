-- Prove2me | Theorems.hex_1e.hex_e2.Thm_GlobalTheory_AdelicLattice_card_quot_smul_top_of_flat
-- name    : GlobalTheory.AdelicLattice.card_quot_smul_top_of_flat
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:58:09.775855+00:00
-- url     : https://prove2.me/theorems/1ee2f3d8-3a68-544b-b668-ee2b48ab0a24
-- title:
--   Adelic Lattice: card quot smul top of flat
-- statement:
--   The Adelic Lattice construction uses the card quot smul top of flat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLatticeQuotPrime.lean#L13-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/CardLatticeQuotPrime.lean#L13-L27

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_a5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSpec
import Definitions.hex_2a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped InnerProductSpace ComplexOrder TensorProduct Pointwise Classical
noncomputable section
open GlobalTheory GlobalTheory.AdelicLattice

theorem GlobalTheory.AdelicLattice.card_quot_smul_top_of_flat {R N : Type} [CommRing R] [IsDomain R] [AddCommGroup N] [Module R N]
    [Module.Finite R N] [Module.Flat R N] (I : Ideal R) [Finite (R ⧸ I)] :
    Nat.card (N ⧸ (I • ⊤ : Submodule R N)) = Nat.card (R ⧸ I) ^ Module.finrank R N := by sorry
