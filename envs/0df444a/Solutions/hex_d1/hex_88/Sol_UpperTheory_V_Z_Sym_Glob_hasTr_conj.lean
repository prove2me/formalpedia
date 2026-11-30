-- Prove2me | solution 1 for UpperTheory.V.Z.Sym.Glob.hasTr_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:33:12.50614+00:00
-- url     : https://prove2.me/submissions/be999ea7-7543-42e7-86ec-cc7c8c0a62a4

import Definitions.hex_1a.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_SmulMkIff
import Definitions.hex_37.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_MemCenterSupExistsScalarMul
import Definitions.hex_97.hex_cb.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_IotaEx
import Definitions.hex_e1.hex_e7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_MassFin
import Definitions.hex_c3.hex_71.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_EmbAlg
import Definitions.hex_99.hex_a2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_StabLe
import Definitions.hex_93.hex_e6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_TraceFibreCardinality_OrbOne
import Definitions.hex_c7.hex_a8.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_FinD
import Definitions.hex_93.hex_bc.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_OneD
import Definitions.hex_b1.hex_de.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_FinMulSupp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField UpperTheory.V.Z.Sym.Loc
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Glob
variable {F : Type} [Field F] [NumberField F] {Δ : F}
namespace UpperTheory.V.Z.Sym.Glob
theorem _root_.solution {K : Type} [Field K] {Δ τ : K} {γ : DX Δ} (h : HasTr γ τ) (y : DX Δ) : HasTr (y⁻¹ * γ * y) τ := by
  obtain ⟨hd, ht⟩ := h
  have hd' : ((γ : GL (Fin 2) (Lsq K Δ)) : Matrix (Fin 2) (Fin 2) (Lsq K Δ)).det = 1 := hd
  refine ⟨?_, ?_⟩
  · show (((y⁻¹ * γ * y : DX Δ) : GL (Fin 2) (Lsq K Δ)) : Matrix (Fin 2) (Fin 2) (Lsq K Δ)).det = 1
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
    rw [Matrix.det_mul, Matrix.det_mul, hd', mul_one, ← Matrix.det_mul, Units.inv_mul, Matrix.det_one]
  · show (((y⁻¹ * γ * y : DX Δ) : GL (Fin 2) (Lsq K Δ)) : Matrix (Fin 2) (Fin 2) (Lsq K Δ)).trace = _
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Units.val_mul]
    have key := Matrix.trace_units_conj ((y : GL (Fin 2) (Lsq K Δ))⁻¹) (mt γ)
    rw [inv_inv] at key
    exact key.trans ht
end UpperTheory.V.Z.Sym.Glob
