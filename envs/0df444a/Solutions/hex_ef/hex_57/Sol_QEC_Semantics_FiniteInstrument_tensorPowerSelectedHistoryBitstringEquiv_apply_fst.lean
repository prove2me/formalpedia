-- Prove2me | solution 1 for QEC.Semantics.FiniteInstrument.tensorPowerSelectedHistoryBitstringEquiv_apply_fst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T11:14:32.659836+00:00
-- url     : https://prove2.me/submissions/ac4727ec-cc8c-4555-b17c-ecdf30453706

import Definitions.hex_1e.hex_f9.Def_QEC_Semantics_Instruments_Selection_SelectedSubsystem
import Definitions.hex_99.hex_6c.Def_QEC_Semantics_ErrorCorrection_QuditSubsystem
import Definitions.hex_29.hex_c7.Def_QEC_Semantics_Instruments_Selection_SelectedSubsystemOperator

set_option autoImplicit false
universe u v
open QEC
open QEC.Semantics
open Classical
open scoped TensorProduct
noncomputable section
open QEC.Semantics.FiniteInstrument
namespace QEC.Semantics.FiniteInstrument
theorem _root_.solution
    {α : Type v} (accepts : α → Prop) [DecidablePred accepts]
    (attempts : Nat) (observedHistory : tensorPowerHistory α attempts)
    (required : Nat)
    (hrequired : required ≤
      (tensorPowerAcceptedIndices accepts attempts observedHistory).card)
    (ι : Type u) [Fintype ι] [DecidableEq ι]
    (basisHistory : tensorPowerHistory (Qubit.Bitstring ι) attempts) :
    (tensorPowerSelectedHistoryBitstringEquiv accepts attempts observedHistory
      required hrequired ι basisHistory).1 =
        tensorPowerSelectedOutputBitstring accepts attempts observedHistory required
          hrequired ι basisHistory := by
  rfl
end QEC.Semantics.FiniteInstrument
