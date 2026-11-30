-- Prove2me | Theorems.hex_19.hex_de.Thm_PI_ProdFormulaE_Tr_trace_pi
-- name    : PI.ProdFormulaE.Tr.trace_pi
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:16:15.541797+00:00
-- url     : https://prove2.me/theorems/19ded648-9246-48bb-9f86-b7523116c67d
-- title:
--   Tr: trace pi
-- statement:
--   The Tr construction uses the trace pi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProductFormulaHaar/TrSumOf.lean#L18-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/ProductFormulaHaar/TrSumOf.lean#L18-L28

import Definitions.hex_e7.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_TrBase
import Definitions.hex_22.hex_fd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ProductFormulaHaar_TrSumOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open IsDedekindDomain NumberField TensorProduct
open PI PI.ProdFormulaE PI.ProdFormulaE.Tr

theorem PI.ProdFormulaE.Tr.trace_pi {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (K : ι → Type*) [∀ i, CommRing (K i)] [∀ i, Algebra R (K i)] [∀ i, Module.Free R (K i)]
    [∀ i, Module.Finite R (K i)] (z : ∀ i, K i) :
    Algebra.trace R (∀ i, K i) z = ∑ i, Algebra.trace R (K i) (z i) := by sorry
