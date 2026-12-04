-- Prove2me | solution 1 for GlobalTheory.Pst.BridgeInd.kw_eq_adjoin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T23:52:13.088241+00:00
-- url     : https://prove2.me/submissions/443bafc6-f88f-44e2-abfb-5e02fa556d88

import Mathlib
import Definitions.hex_e0.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalFilDR
import Definitions.hex_9d.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDimensionalAdjoinRange
import Definitions.hex_40.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIndepBridge
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_9f.hex_70.Thm_GlobalTheory_PlaceBridge_finiteDimensional_adjoin_range


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain GlobalTheory.Pst Formalism.WeaklyAdmissibleFiltrations TensorProduct Module
open GlobalTheory GlobalTheory.Pst
open GlobalTheory.Pst.BridgeInd
variable {l : ℕ} [Fact l.Prime] {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω]
  {Gw : Subgroup (Ω ≃ₐ[E] Ω)} {O : Type} [CommRing O] [Algebra ℤ_[l] O] [TopologicalSpace O]
namespace GlobalTheory.Pst.BridgeInd
theorem _root_.solution (B : LocBridge l E Ω Gw O) :
    B.Kw.1 = IntermediateField.adjoin ℚ_[l] (Set.range fun x : E => B.j (algebraMap E Ω x)) := by
  set S := IntermediateField.adjoin ℚ_[l] (Set.range fun x : E => B.j (algebraMap E Ω x)) with hS
  have hfin : FiniteDimensional ℚ_[l] S :=
    GlobalTheory.PlaceBridge.finiteDimensional_adjoin_range (B.j.comp (algebraMap E Ω))
  have hcl : IsClosed (S : Set (Om l)) :=
    Submodule.closed_of_finiteDimensional (S.toSubalgebra.toSubmodule)
  refine le_antisymm (fun x hx => ?_) ?_
  · have h1 := B.j_dense hx
    have h2 : closure (Set.range fun x : E => B.j (algebraMap E Ω x)) ⊆ (S : Set (Om l)) :=
      closure_minimal (IntermediateField.subset_adjoin _ _) hcl
    exact h2 h1
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨x, rfl⟩
    exact B.j_E x
end GlobalTheory.Pst.BridgeInd
