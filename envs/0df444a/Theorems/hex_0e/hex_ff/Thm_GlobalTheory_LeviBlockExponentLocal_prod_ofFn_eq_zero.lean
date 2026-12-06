-- Prove2me | Theorems.hex_0e.hex_ff.Thm_GlobalTheory_LeviBlockExponentLocal_prod_ofFn_eq_zero
-- name    : GlobalTheory.LeviBlockExponentLocal.prod_ofFn_eq_zero
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:53:11.382784+00:00
-- url     : https://prove2.me/theorems/0eff11be-3925-5dbe-adf5-cf43e6ef9ec0
-- title:
--   Levi Block Exponent Local: prod of Fn eq zero
-- statement:
--   The Levi Block Exponent Local construction uses the prod of Fn eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorOfCharCentral.lean#L10-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CellFunctorOfCharCentral.lean#L10-L30

import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Theorems.hex_ba.hex_16.Thm_GlobalTheory_CuspGeneric_IsMir_succ
import Theorems.hex_08.hex_94.Thm_GlobalTheory_Eis_EisRegularAt_succ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory.SmGL GlobalTheory.PRep
open GlobalTheory GlobalTheory.LeviBlockExponentLocal

theorem GlobalTheory.LeviBlockExponentLocal.prod_ofFn_eq_zero {V : Type} [AddCommGroup V] [Module ℂ V] (A : Module.End ℂ V) :
    ∀ (M : ℕ) (S : Fin (M + 1) → Submodule ℂ V) (c : Fin M → ℂ),
      (∀ t : Fin M, ∀ v ∈ S t.succ, A v - c t • v ∈ S t.castSucc) → S 0 = ⊥ →
        ∀ v ∈ S (Fin.last M), polyAt A (List.ofFn c) v = 0 := by sorry
