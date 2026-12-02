-- Prove2me | Theorems.hex_2b.hex_40.Thm_SandwichedRenyiRelativeEntropy_umegakiNorm_eq_toContinuousLinearMap
-- name    : SandwichedRenyiRelativeEntropy.umegakiNorm_eq_toContinuousLinearMap
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-12-02T00:43:38.724199+00:00
-- url     : https://prove2.me/theorems/2b40e9a3-0d56-57df-b857-70b2f76967b1
-- title:
--   Sandwiched Renyi Relative Entropy: umegaki Norm eq to Continuous Linear Map
-- statement:
--   The Sandwiched Renyi Relative Entropy construction uses the umegaki Norm eq to Continuous Linear Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneCore.lean#L33-L41
-- source:
--   https://github.com/Hayata-Yamasaki-Group/lean-quantum/blob/a1256b75b8df99c8b2112a771f5a470d5e06648e/Quantum/QuantumEntropy/UmegakiDPI/AlphaOneCore.lean#L33-L41

import Definitions.hex_d1.hex_bb.Def_Quantum_QuantumEntropy_Common_Support
import Definitions.hex_91.hex_12.Def_Quantum_QuantumEntropy_CFCTransport
import Definitions.hex_42.hex_dd.Def_Quantum_QuantumEntropy_UmegakiDPI_AlphaOneCore
set_option autoImplicit true
open SandwichedRenyiRelativeEntropy
open GeneralizedPerspectiveFunction QuantumState QuantumChannel MeasureTheory
open scoped ComplexOrder NNReal Topology
universe u
variable {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ]

theorem SandwichedRenyiRelativeEntropy.umegakiNorm_eq_toContinuousLinearMap
    {ℋ : Type u} [Qudit ℋ] [Nontrivial ℋ] (ρ σ : L ℋ) :
    umegakiNorm ρ σ =
      (Tr (((ρ.toContinuousLinearMap *
        (CFC.log ρ.toContinuousLinearMap - CFC.log σ.toContinuousLinearMap) : B ℋ) :
          L ℋ))).re / (Tr ρ).re := by sorry
