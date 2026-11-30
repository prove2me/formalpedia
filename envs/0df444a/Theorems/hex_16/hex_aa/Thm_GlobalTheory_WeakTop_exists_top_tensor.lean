-- Prove2me | Theorems.hex_16.hex_aa.Thm_GlobalTheory_WeakTop_exists_top_tensor
-- name    : GlobalTheory.WeakTop.exists_top_tensor
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T03:19:53.849257+00:00
-- url     : https://prove2.me/theorems/16aa27c6-0ad1-552b-8965-e62a6eb3efb0
-- title:
--   Weak Top: exists top tensor
-- statement:
--   The Weak Top construction uses the exists top tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWeakTopologyWittTiltTensor.lean#L236-L268
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsWeakTopologyWittTiltTensor.lean#L236-L268

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_32.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IsAlgClosedTiltFieldAndValuationRing
import Definitions.hex_7d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOrbitPadicComplex
import Definitions.hex_e5.hex_06.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsContinuousGaloisLatticeMatrixIntegral
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_a1.hex_62.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWeakTopologyWittTiltTensor
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Filter Topology TensorProduct
open GlobalTheory GlobalTheory.WeakTop
variable {R O W T ι : Type} [CommRing R] [CommRing O] [Algebra R O] [CommRing W] [Algebra R W]
  [AddCommGroup T] [Module O T] [Module R T] [IsScalarTower R O T] [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.WeakTop.exists_top_tensor [TopologicalSpace R] [TopologicalSpace W] [IsTopologicalRing W]
    [T2Space W] [TopologicalSpace T] [CompactSpace T] {G : Type} [TopologicalSpace G]
    (b : Module.Basis ι R T) (hb : ∀ i, Continuous fun t => b.repr t i)
    (hc : Continuous (algebraMap R W)) (hi : Function.Injective (algebraMap R W))
    (σ : G → (W →ₐ[R] W)) (hσ : Continuous fun q : G × W => σ q.1 q.2)
    (ρ : G → (T →ₗ[O] T)) (hρ : ∀ i j, Continuous fun g => b.repr (ρ g (b j)) i) :
    ∃ τ : TopologicalSpace ((O ⊗[R] W) ⊗[O] T), letI := τ
      T2Space ((O ⊗[R] W) ⊗[O] T) ∧ IsTopologicalAddGroup ((O ⊗[R] W) ⊗[O] T) ∧
      Continuous (fun q : G × ((O ⊗[R] W) ⊗[O] T) => TensorProduct.map
        (Algebra.TensorProduct.map (AlgHom.id O O) (σ q.1)).toLinearMap (ρ q.1) q.2) ∧
      Topology.IsEmbedding (fun t : T => (1 : O ⊗[R] W) ⊗ₜ[O] t) := by sorry
