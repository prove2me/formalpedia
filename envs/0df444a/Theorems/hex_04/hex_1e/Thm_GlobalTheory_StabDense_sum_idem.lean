-- Prove2me | Theorems.hex_04.hex_1e.Thm_GlobalTheory_StabDense_sum_idem
-- name    : GlobalTheory.StabDense.sum_idem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T20:29:11.192476+00:00
-- url     : https://prove2.me/theorems/041e2fa2-f49c-517e-86c5-53af1719749d
-- title:
--   Stab Dense: sum idem
-- statement:
--   The Stab Dense construction uses the sum idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemClosedSubgroupOfLocalStabilizerPairs.lean#L42-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemClosedSubgroupOfLocalStabilizerPairs.lean#L42-L46

import Mathlib
import Definitions.hex_34.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsDetInt
import Definitions.hex_cf.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IdempotentTwistedGroupEndomorphismStatement
import Definitions.hex_6e.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_TendstoFinitePlaceTruncationAdeleEStatement
import Definitions.hex_d8.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemClosedSubgroupOfLocalStabilizerPairs
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.WeilParts GlobalTheory.VecInv
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.StabDense
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.StabDense.sum_idem {R ι : Type} [CommRing R] (p : ι → R) (s : Finset ι) (h : ∀ i, p i * p i = p i)
    (h0 : ∀ i j, i ≠ j → p i * p j = 0) : (∑ i ∈ s, p i) * (∑ i ∈ s, p i) = ∑ i ∈ s, p i := by sorry
