-- Prove2me | Theorems.hex_23.hex_bf.Thm_SandwichedRenyiRelativeEntropy_pdSetLM_of_nonneg_isUnit
-- name    : SandwichedRenyiRelativeEntropy.pdSetLM_of_nonneg_isUnit
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T02:32:41.378282+00:00
-- url     : https://prove2.me/theorems/23bf526a-198b-5cf2-a45b-2ab2cced614a
-- title:
--   Sandwiched Renyi Relative Entropy: pd Set LM of nonneg is Unit
-- statement:
--   From non-negativity and invertibility, conclude positive-definiteness in `pdSetLM`
--       (the spectrum is `≥ 0` by positivity and avoids `0` by invertibility).
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/Cone.lean#L301-L304
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/SandwichedRenyi/QuasiJensen/Cone.lean#L301-L304

import Definitions.hex_38.hex_5a.Def_Quantum_QuantumEntropy_Common_PositiveDefinitePerturbation
import Definitions.hex_73.hex_08.Def_Quantum_QuantumEntropy_Common_OperatorScalarTower
import Definitions.hex_8d.hex_58.Def_Quantum_QuantumEntropy_SandwichedRenyiRelativeEntropy
import Definitions.hex_b7.hex_8d.Def_Quantum_QuantumEntropy_HaarUnitaryMeasureCore
import Definitions.hex_7c.hex_ec.Def_Quantum_QuantumEntropy_TensorCFCCore
import Definitions.hex_d2.hex_5e.Def_Quantum_QuantumEntropy_SandwichedRenyi_QuasiJensen_Cone
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open QuantumState QuantumChannel MeasureTheory TensorProduct
open GeneralizedPerspectiveFunction
open scoped ComplexOrder NNReal Topology
universe u

theorem SandwichedRenyiRelativeEntropy.pdSetLM_of_nonneg_isUnit {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]
    {A : L ℋ} (h_nn : (0 : L ℋ) ≤ A) (h_unit : IsUnit A) : A ∈ pdSetLM (ℋ := ℋ) := by sorry
