-- Prove2me | solution 1 for QEC.Semantics.FiniteInstrument.tensorPowerHistoryConditionedInstrument_sum_bornWeight_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T20:22:28.382616+00:00
-- url     : https://prove2.me/submissions/09dedbfd-006c-4e1c-9283-1d700adb8d37

import Definitions.hex_1e.hex_f9.Def_QEC_Semantics_Instruments_Selection_SelectedSubsystem
import Definitions.hex_19.hex_3b.Def_QEC_Semantics_Channels_Instrument
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
import Definitions.hex_a8.hex_20.Def_QEC_Semantics_Instruments_TensorPower_ConditionedChannel
import Theorems.hex_2e.hex_c6.Thm_QEC_Semantics_FiniteInstrument_tensorPowerHistoryConditionedInstrument_complete
import Theorems.hex_a7.hex_62.Thm_QEC_Semantics_FiniteInstrument_sum_bornWeight_eq_one


set_option autoImplicit false
universe v w
open QEC
open QEC.Semantics
open Classical
open scoped BigOperators ComplexOrder TensorProduct
noncomputable section
open QEC.Semantics.FiniteInstrument
namespace QEC.Semantics.FiniteInstrument
theorem _root_.solution
    {ι : Type} [Fintype ι] [DecidableEq ι]
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]
    {κ : Type v} [Fintype κ] {Ω : Type w} [Fintype Ω]
    (I : FiniteInstrument κ Ω H (Qubit.QubitRegister ι))
    (accepts : Ω → Prop) [DecidablePred accepts]
    (attempts required : Nat)
    (shortageState : DensityOperator (Qubit.QubitRegister (Fin required × ι)))
    (hI : I.kraus.Complete)
    (rho : DensityOperator (tensorPowerCarrier H attempts)) :
    ∑ outcome,
      (tensorPowerHistoryConditionedInstrument I accepts attempts required shortageState).bornWeight
        outcome rho = 1 :=
  FiniteInstrument.sum_bornWeight_eq_one
    (tensorPowerHistoryConditionedInstrument I accepts attempts required shortageState)
    (tensorPowerHistoryConditionedInstrument_complete I accepts attempts required shortageState hI)
    rho
end QEC.Semantics.FiniteInstrument
