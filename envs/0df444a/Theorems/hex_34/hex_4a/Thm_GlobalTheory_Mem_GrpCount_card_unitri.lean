-- Prove2me | Theorems.hex_34.hex_4a.Thm_GlobalTheory_Mem_GrpCount_card_unitri
-- name    : GlobalTheory.Mem.GrpCount.card_unitri
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:43:18.732414+00:00
-- url     : https://prove2.me/theorems/344a13ae-8752-5c24-97d3-826318aec8b7
-- title:
--   Grp Count: card unitri
-- statement:
--   The Grp Count construction uses the card unitri property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PinsCardIndexRanks.lean#L14-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PinsCardIndexRanks.lean#L14-L65

import Mathlib
import Definitions.hex_86.hex_f5.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_StableIffCarrierEq
import Definitions.hex_e3.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PinsCardIndexRanks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.IndefR.RecTie Formalism.IndefR.Lev Formalism.L2.Rows GlobalTheory.Mem GlobalTheory.Mem.R3
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GrpCount
variable {κ : Type} [CommRing κ] {r : ℕ}

theorem GlobalTheory.Mem.GrpCount.card_unitri (Fr : Fin r → Fin r → Prop) (hFr : ∀ i j, Fr i j → i < j) (H : Subgroup (GL (Fin r) κ))
    (hH : ∀ g : GL (Fin r) κ, g ∈ H ↔ (∀ i j, j < i → (g : Matrix (Fin r) (Fin r) κ) i j = 0) ∧
      (∀ i, (g : Matrix (Fin r) (Fin r) κ) i i = 1) ∧
      ∀ i j, i < j → ¬ Fr i j → (g : Matrix (Fin r) (Fin r) κ) i j = 0) :
    Nat.card H = Nat.card κ ^ Nat.card {p : Fin r × Fin r // Fr p.1 p.2} := by sorry
