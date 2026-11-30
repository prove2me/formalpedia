-- Prove2me | Theorems.hex_08.hex_1e.Thm_GlobalTheory_SpanLattice_exists_fullLattice_of_fg
-- name    : GlobalTheory.SpanLattice.exists_fullLattice_of_fg
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T03:54:26.323091+00:00
-- url     : https://prove2.me/theorems/081e45b9-0b59-45b8-adec-019213411aa2
-- title:
--   Span Lattice: exists full Lattice of fg
-- statement:
--   The Span Lattice construction uses the exists full Lattice of fg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsFullLatticeOfFg.lean#L14-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/ExistsFullLatticeOfFg.lean#L14-L90

import Mathlib
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_46.hex_cb.Def_Formalism_HarderNarasimhan_FinalCor
import Definitions.hex_ba.hex_ac.Def_Formalism_QuotientMetricDivisors_ReductionLemmaZero
import Definitions.hex_fd.hex_0b.Def_Formalism_QuotientMetricDivisors_FinalW
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_db.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFullLatticeOfFg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues
open scoped Matrix ComplexOrder
open GlobalTheory GlobalTheory.SpanLattice
open Formalism.L2.GlobalTheoryTheory.HLatOps

theorem GlobalTheory.SpanLattice.exists_fullLattice_of_fg :
    ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (n : ℕ)
      (X : InfinitePlace K → Matrix (Fin n) (Fin n) ℂ), (∀ v, IsUnit (X v).det) →
      ∀ N : Submodule (𝓞 K) (Fin n → K), N.FG →
      ∃ (j : ℕ) (e : Fin j → Fin n → K) (Y : InfinitePlace K → Matrix (Fin j) (Fin j) ℂ)
        (L : Submodule (𝓞 K) (Fin j → K)), LinearIndependent K e ∧ (∀ v, IsUnit (Y v).det) ∧
        Submodule.IsLattice K L ∧ (∀ x : Fin j → K, x ∈ L ↔ ∑ i, x i • e i ∈ N) ∧
        (∀ v, gram Y v (fun i => (Pi.single i 1 : Fin j → K)) = gram X v e) ∧
        lcv Y L = lcv X N := by sorry
