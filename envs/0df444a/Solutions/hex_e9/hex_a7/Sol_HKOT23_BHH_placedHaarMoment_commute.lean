-- Prove2me | solution 1 for HKOT23.BHH.placedHaarMoment_commute
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:01:35.343043+00:00
-- url     : https://prove2.me/submissions/5ba50893-7a6b-4739-81c5-9c1843b6e7ee

import Definitions.hex_b9.hex_3c.Def_HKOT23Verified_HKOT23CanonicalHaar
import Definitions.hex_38.hex_d7.Def_HKOT23Verified_HKOT23LocalCircuitArchitecture
import Definitions.hex_7a.hex_66.Def_HKOT23Verified_HKOT23LocalCircuitFeatures
import Definitions.hex_52.hex_37.Def_HKOT23Verified_HKOT23LocalEmbeddingHom
import Definitions.hex_43.hex_9a.Def_HKOT23Verified_HKOT23LocalStepLaw
import Definitions.hex_32.hex_ea.Def_HKOT23Verified_HKOT23MomentRepresentationAlgebra
import Definitions.hex_42.hex_66.Def_HKOT23Verified_HKOT23PlacedHaarProjection
import Definitions.hex_73.hex_7f.Def_HKOT23Verified_HKOT23TPEContraction
import Definitions.hex_1e.hex_54.Def_HKOT23Verified_Section5TraceTools
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_28.hex_af.Def_QuantumLTF_Membership_Supplement_thm49_primitives
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory QAlgorithms QuantumLTF.Membership

namespace HKOT23.BHH

theorem adjacentWires_disjoint {b : ℕ} (hb : 2 ≤ b) (i j : Fin (b-1))
    (hij : i.val+1 < j.val ∨ j.val+1 < i.val) :
    Disjoint (Set.range (adjacentWires hb i)) (Set.range (adjacentWires hb j)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨a,rfl⟩ ⟨c,hc⟩
  have he := congrArg Fin.val hc
  change j.val+c.val=i.val+a.val at he
  have ha := a.isLt
  have hc := c.isLt
  omega

/-- Gates on disjoint adjacent pairs commute in the actual original
register, before taking any moment or Haar average. -/
theorem localEmbeddedUnitary_commute {b : ℕ} (hb : 2 ≤ b) (i j : Fin (b-1))
    (hij : i.val+1 < j.val ∨ j.val+1 < i.val)
    (U V : Matrix.unitaryGroup (Fin 4) ℂ) :
    localEmbeddedUnitary hb i U*localEmbeddedUnitary hb j V=
      localEmbeddedUnitary hb j V*localEmbeddedUnitary hb i U := by
  apply Subtype.ext
  let F := section5_reindex_hom (bitsEquivFin b)
  change F (embedOp (localGateMatrix U) (adjacentWires hb i))*
      F (embedOp (localGateMatrix V) (adjacentWires hb j))=
    F (embedOp (localGateMatrix V) (adjacentWires hb j))*
      F (embedOp (localGateMatrix U) (adjacentWires hb i))
  exact (F.map_mul' _ _).symm.trans
    ((congrArg F (Thm49Primitives.embedOp_comm_of_disjoint _ _ _ _
      (adjacentWires_disjoint hb i j hij))).trans (F.map_mul' _ _))

theorem placedMoment_integrable {b : ℕ} (hb : 2 ≤ b) (edge : Fin (b-1)) (k : ℕ) :
    Integrable (fun U : Matrix.unitaryGroup (Fin 4) ℂ =>
      HKOT23.unitaryMomentMap (2^b) k (localEmbeddedUnitary hb edge U))
      (QAlgorithms.Schur.unitaryHaar 4) := by
  letI : IsProbabilityMeasure (QAlgorithms.Schur.unitaryHaar 4) := canonicalHaar_probability 4
  exact ((HKOT23.unitaryMomentMap_continuous (2^b) k).comp
    (localEmbeddedUnitary_continuous hb edge)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem integral_mul_integral_commute {X Y R : Type*}
    [MeasurableSpace X] [MeasurableSpace Y]
    [NormedRing R] [NormedAlgebra ℝ R] [CompleteSpace R]
    (μ : Measure X) (ν : Measure Y) (f : X → R) (g : Y → R)
    (hf : Integrable f μ) (hg : Integrable g ν)
    (hcomm : ∀ x y,f x*g y=g y*f x) :
    (∫ x,f x ∂μ)*(∫ y,g y ∂ν)=(∫ y,g y ∂ν)*(∫ x,f x ∂μ) := by
  rw [← integral_mul_const_of_integrable hf,← integral_const_mul_of_integrable hf]
  apply integral_congr_ae
  filter_upwards [] with x
  rw [← integral_const_mul_of_integrable hg,← integral_mul_const_of_integrable hg]
  exact integral_congr_ae (Filter.Eventually.of_forall (hcomm x))





end HKOT23.BHH

end
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory QAlgorithms QuantumLTF.Membership
namespace HKOT23.BHH
end HKOT23.BHH
open HKOT23.BHH

theorem solution {b : ℕ} (hb : 2 ≤ b) (i j : Fin (b-1)) (k : ℕ)
    (hij : i.val+1 < j.val ∨ j.val+1 < i.val) :
    HKOT23.BHH.placedHaarMoment hb i k*HKOT23.BHH.placedHaarMoment hb j k=
      HKOT23.BHH.placedHaarMoment hb j k*HKOT23.BHH.placedHaarMoment hb i k := by
  letI : CompleteSpace (EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k)) :=
    inferInstanceAs (CompleteSpace (PiLp 2 (fun _ : HKOT23.MomentIndex (2^b) k => ℂ)))
  letI : CompleteSpace (EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k) →L[ℂ]
      EuclideanSpace ℂ (HKOT23.MomentIndex (2^b) k)) :=
    ContinuousLinearMap.instCompleteSpace (σ := RingHom.id ℂ)
  apply HKOT23.BHH.integral_mul_integral_commute _ _ _ _
    (HKOT23.BHH.placedMoment_integrable hb i k) (HKOT23.BHH.placedMoment_integrable hb j k)
  intro U V
  rw [← HKOT23.unitaryMomentMap_mul,← HKOT23.unitaryMomentMap_mul,
    HKOT23.BHH.localEmbeddedUnitary_commute hb i j hij]
