-- Prove2me | solution 1 for GlobalTheory.PairingOpNorm.bilin_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T11:59:00.460277+00:00
-- url     : https://prove2.me/submissions/4f481d7e-236a-4c1b-a257-f3b95d1f6fe7

import Mathlib
import Definitions.hex_f6.hex_83.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FactorBounds
import Definitions.hex_fd.hex_ab.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeightedNormSquareRows
import Definitions.hex_cb.hex_ba.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_OrthogonalNormSquareSum
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_79.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OpNormAtPairingSqLeOfValueBound
import Theorems.hex_fa.hex_53.Thm_GlobalTheory_PairingOpNorm_continuous_cnorm
import Theorems.hex_8b.hex_7b.Thm_Formalism_BasicNotions_denseRange_embedding_of_isComplex
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_ab.hex_6d.Thm_Reformulated_AutPerF_Bst_induction_on


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColRows
open GlobalTheory GlobalTheory.PairingOpNorm
open Matrix
namespace GlobalTheory.PairingOpNorm
theorem _root_.solution {K : Type} [Field K] [NumberField K] [IsTotallyComplex K] (c n : ℕ)
    (X : Matrix (Fin c) (Fin c) ℂ) (X0 : Matrix (Fin n) (Fin n) ℂ) (S : Matrix (Fin n) (Fin c) ℂ)
    (v : InfinitePlace K) (C : ℝ)
    (h : ∀ (y : Fin c → K) (F : Fin n → K), ‖(fun j => v.embedding (F j)) ⬝ᵥ (S *ᵥ fun i => v.embedding (y i))‖ ≤
      C * Formalism.HermitianLatticesTheory.cnorm (X0⁻¹ *ᵥ fun j => v.embedding (F j)) * Formalism.HermitianLatticesTheory.cnorm (X⁻¹ *ᵥ fun i => v.embedding (y i)))
    (u : Fin n → ℂ) (z : Fin c → ℂ) :
    ‖u ⬝ᵥ (S *ᵥ z)‖ ≤ C * Formalism.HermitianLatticesTheory.cnorm (X0⁻¹ *ᵥ u) * Formalism.HermitianLatticesTheory.cnorm (X⁻¹ *ᵥ z) := by
  have hv : v.IsComplex := IsTotallyComplex.isComplex v
  have hd : DenseRange (Prod.map (Pi.map (fun _ : Fin n => (v.embedding : K → ℂ)))
      (Pi.map (fun _ : Fin c => (v.embedding : K → ℂ)))) :=
    DenseRange.prodMap (DenseRange.piMap (fun _ => denseRange_embedding_of_isComplex v hv))
      (DenseRange.piMap (fun _ => denseRange_embedding_of_isComplex v hv))
  have key : ∀ p : (Fin n → ℂ) × (Fin c → ℂ),
      ‖p.1 ⬝ᵥ (S *ᵥ p.2)‖ ≤ C * Formalism.HermitianLatticesTheory.cnorm (X0⁻¹ *ᵥ p.1) * Formalism.HermitianLatticesTheory.cnorm (X⁻¹ *ᵥ p.2) := by
    intro p
    induction p using hd.induction_on with
    | hp =>
      apply isClosed_le
      · exact (Continuous.dotProduct continuous_fst
          (Continuous.matrix_mulVec continuous_const continuous_snd)).norm
      · exact (continuous_const.mul (continuous_cnorm.comp
          (Continuous.matrix_mulVec continuous_const continuous_fst))).mul
          (continuous_cnorm.comp (Continuous.matrix_mulVec continuous_const continuous_snd))
    | ih q => exact h q.2 q.1
  exact key (u, z)
end GlobalTheory.PairingOpNorm
