-- Prove2me | solution 1 for P2M_GlobalTheory_CellFirstDet_prod__val_6416faa5877d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T11:59:28.291274+00:00
-- url     : https://prove2.me/submissions/a4335c9f-53e8-4297-989d-44463543fac2

import Mathlib
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_c0.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HasFiniteLengthOfIsIrreducible
import Definitions.hex_97.hex_41.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_BernsteinUnitaryProductIrreducible
import Definitions.hex_5c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubSmulMemOfEquiv
import Definitions.hex_dc.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockRepEquivFirst
import Definitions.hex_8d.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FirstCellFunctorEquiv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL Matrix
noncomputable section
open GlobalTheory GlobalTheory.CellFirstDet
open DetProdCells
open scoped TensorProduct
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable (χ₁ χ₂ : kˣ →* ℂˣ) (u v : ℕ)
namespace GlobalTheory.CellFirstDet
theorem _root_.solution (φ : ProdSp χ₁ χ₂ u v) (x y : GL (Fin (u + v)) k) :
    (prod₂ (detRep (Fin u) (χ₁ * absPow k (1 / 2))) (detRep (Fin v) χ₂) x φ).1.1 y = φ.1.1 (y * x) := rfl
end GlobalTheory.CellFirstDet
