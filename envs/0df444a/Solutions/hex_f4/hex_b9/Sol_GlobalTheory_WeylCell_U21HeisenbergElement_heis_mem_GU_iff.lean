-- Prove2me | solution 1 for GlobalTheory.WeylCell.U21HeisenbergElement.heis_mem_GU_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:21:12.447669+00:00
-- url     : https://prove2.me/submissions/5f2c4813-1809-45ba-ab15-515836f2d9d3

import Mathlib
import Definitions.hex_d8.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvUAbsU
import Definitions.hex_c8.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemShellUIffDepth
import Definitions.hex_19.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SwapLtSwapIffOfAddTwo
import Definitions.hex_18.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsOpenIsCompactUnitaryIntegralPoints
import Definitions.hex_b9.hex_85.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_FIwasawa
import Definitions.hex_88.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryThreeRankOneSphericalVectorCellValue
import Theorems.hex_e2.hex_f9.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_heisM_apply
import Theorems.hex_39.hex_0c.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_heis_inv_val
import Theorems.hex_3f.hex_a7.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_heis_val
import Theorems.hex_aa.hex_29.Thm_GlobalTheory_WeylCell_U21HeisenbergElement_map_heisM_rev
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open MeasureTheory Matrix
open scoped NNReal TensorProduct
noncomputable section
namespace GlobalTheory.LGrp
open GlobalTheory.PRep
section Unitary
open Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {α : Type} [LinearOrder α]
omit [Valued L (WithZero (Multiplicative ℤ))]
end Unitary
end GlobalTheory.LGrp
end
end
section
open MeasureTheory Matrix
open scoped NNReal TensorProduct
noncomputable section
namespace GlobalTheory.LGrp
open GlobalTheory.PRep
section Unitary
open Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {α : Type} [LinearOrder α]
omit [Valued L (WithZero (Multiplicative ℤ))]
end Unitary
end GlobalTheory.LGrp
end
end
section
open MeasureTheory Matrix
open scoped NNReal TensorProduct
noncomputable section
namespace GlobalTheory.LGrp
open GlobalTheory.PRep
section Unitary
open Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {α : Type} [LinearOrder α]
omit [Valued L (WithZero (Multiplicative ℤ))]
end Unitary
end GlobalTheory.LGrp
end
end
section
open MeasureTheory Matrix
open scoped NNReal TensorProduct
noncomputable section
namespace GlobalTheory.LGrp
open GlobalTheory.PRep
section Unitary
open Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {α : Type} [LinearOrder α]
omit [Valued L (WithZero (Multiplicative ℤ))]
end Unitary
end GlobalTheory.LGrp
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.SatakeBound GlobalTheory.WeylCell Formalism.UG GlobalTheory.WeylCell.WeylUnipotentShell
open GlobalTheory GlobalTheory.WeylCell GlobalTheory.WeylCell.U21HeisenbergElement
variable {L : Type} [Field L]
theorem solution (σ : L →+* L) {n : ℕ} {i j k : Fin n} (hij : i ≠ j) (hjk : j ≠ k) (hik : i ≠ k)
    (hr : i.rev = k) (hj : j.rev = j) (p q r : L) :
    Heisenberg₂ hij hjk hik p q r ∈ GU σ n ↔ σ q = -p ∧ σ p = -q ∧ σ r = p * q - r := by
  rw [GlobalTheory.LGrp.mem_GU_iff]
  simp only [heis_inv_val, heis_val, map_heisM_rev σ hr hj]
  constructor
  · intro h
    have h1 := h i j
    have h2 := h j k
    have h3 := h i k
    simp [heisM_apply, hij, hjk, hik, hij.symm, hjk.symm, hik.symm] at h1 h2 h3
    exact ⟨h1.symm, h2.symm, h3.symm⟩
  · rintro ⟨h1, h2, h3⟩ s t
    rw [h1, h2, h3]
