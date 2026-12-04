-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.MemQ.iota_starProjection_Qsp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T21:18:20.858149+00:00
-- url     : https://prove2.me/submissions/7e2e40d0-3ebf-43ee-bdd8-e6b9dc0380f7

import Mathlib
import Definitions.hex_b7.hex_9d.Def_Formalism_LocalToGlobal_Divisibility_DivisionCompatibleToSub2Indef2
import Definitions.hex_28.hex_2a.Def_Formalism_LocalToGlobal_Divisibility_TiedLemmas
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_73.hex_dd.Def_Formalism_LocalToGlobal_HilbertRowConditions_CenterIdempotentAction
import Definitions.hex_6a.hex_f2.Def_Formalism_LocalRingCardinality_DataBu
import Definitions.hex_ab.hex_28.Def_Formalism_QuotientMetricDivisors_ClassSumDualLe
import Definitions.hex_f4.hex_e4.Def_Formalism_LocalRingCardinality_DataRows
import Definitions.hex_e4.hex_9d.Def_Formalism_HermitianLattices_StatementMaj
import Definitions.hex_97.hex_96.Def_Formalism_LocalToGlobal_Divisibility_GoodPartHermitianSpec
import Definitions.hex_88.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IndefiniteSideRowLatticeAdopted

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Rows
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MemQ
namespace GlobalTheory.CompanionTheory.MemQ
theorem _root_.solution {D : D7} {EE : Type} [NormedAddCommGroup EE] [InnerProductSpace ℂ EE]
    [FiniteDimensional ℂ EE] (X : RowSide D EE) (μ : D.what₂.Tup) {x : X.Amb μ} (hx : x ∈ X.V0 μ) :
    X.iota μ ((X.Qsp μ).starProjection x) = X.iota μ x := by
  have hQV : X.Qsp μ ≤ X.V0 μ := inf_le_left
  have hQU : X.Qsp μ ≤ (X.Usp μ)ᗮ := inf_le_right
  have hUV : X.Usp μ ≤ X.V0 μ := inf_le_left
  have hUker : X.Usp μ ≤ LinearMap.ker (X.iota μ) := inf_le_right
  have hUQ : X.Usp μ ≤ (X.Qsp μ)ᗮ :=
    (Submodule.le_orthogonal_orthogonal _).trans (Submodule.orthogonal_le hQU)

  set y := x - (X.Qsp μ).starProjection x with hy
  have hyV : y ∈ X.V0 μ := (X.V0 μ).sub_mem hx (hQV ((X.Qsp μ).starProjection_apply_mem x))
  have hyQ : y ∈ (X.Qsp μ)ᗮ := (X.Qsp μ).sub_starProjection_mem_orthogonal x

  set z := y - (X.Usp μ).starProjection y with hz
  have hzQ : z ∈ X.Qsp μ :=
    ⟨(X.V0 μ).sub_mem hyV (hUV ((X.Usp μ).starProjection_apply_mem y)),
      (X.Usp μ).sub_starProjection_mem_orthogonal y⟩
  have hzQ' : z ∈ (X.Qsp μ)ᗮ := (X.Qsp μ)ᗮ.sub_mem hyQ (hUQ ((X.Usp μ).starProjection_apply_mem y))
  have hz0 : z = 0 := by
    have := Submodule.inf_orthogonal_eq_bot (X.Qsp μ)
    have hmem : z ∈ X.Qsp μ ⊓ (X.Qsp μ)ᗮ := ⟨hzQ, hzQ'⟩
    rw [this] at hmem
    exact (Submodule.mem_bot ℂ).mp hmem
  have hyU : y ∈ X.Usp μ := by
    have : y = (X.Usp μ).starProjection y := sub_eq_zero.mp hz0
    rw [this]
    exact (X.Usp μ).starProjection_apply_mem y
  have hiy : X.iota μ y = 0 := hUker hyU
  have hsplit : x = (X.Qsp μ).starProjection x + y := by rw [hy]; abel
  calc X.iota μ ((X.Qsp μ).starProjection x)
      = X.iota μ ((X.Qsp μ).starProjection x) + X.iota μ y := by rw [hiy, add_zero]
    _ = X.iota μ x := by rw [← map_add, ← hsplit]
end GlobalTheory.CompanionTheory.MemQ
