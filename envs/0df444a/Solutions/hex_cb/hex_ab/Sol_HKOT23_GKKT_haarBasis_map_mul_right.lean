-- Prove2me | solution 1 for HKOT23.GKKT.haarBasis_map_mul_right
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T22:03:51.695023+00:00
-- url     : https://prove2.me/submissions/d753ec83-fdd3-4e93-abe3-cd5afe300d9c

import Definitions.hex_55.hex_2c.Def_HKOT23Verified_HKOT23HaarRightInvariant
import Definitions.hex_30.hex_bc.Def_HKOT23_BornMoments
import Definitions.hex_c0.hex_e8.Def_HKOT23_MomentEstimator
import Definitions.hex_64.hex_93.Def_HKOT23_PureTomography
import Definitions.hex_4d.hex_69.Def_HKOT23_TPEContraction
import Definitions.hex_f8.hex_f9.Def_IncoherentPurity_Adaptive_Analytic
import Definitions.hex_6d.hex_5c.Def_IncoherentPurity_Adaptive_Estimators
import Definitions.hex_64.hex_21.Def_QAlgorithms_Defs_MatrixDistances
import Definitions.hex_9a.hex_b5.Def_QuantumLTF_Membership_Supplement_measChannelOut
import Definitions.hex_55.hex_1b.Def_QuantumLTF_Membership_Supplement_padKet
import Definitions.hex_85.hex_7d.Def_QuantumLTF_Membership_Uncontrolled
import Definitions.hex_5b.hex_97.Def_QuantumLTF_Membership_gates12
import Definitions.hex_0a.hex_55.Def_QuantumLTF_Membership_gatesRev
import Mathlib
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_8b.hex_b4.Thm_QAlgorithms_Papers_Independent_Frontier30_P28_trace_norm_contraction
attribute [local instance] HKOT23.GKKT.haarRightSourceMeasurable
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory TopologicalSpace
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT
open IncoherentPurity.Adaptive (HaarBasis)
attribute [local instance] HKOT23.GKKT.haarRightSourceMeasurable

theorem solution {d : ℕ} (H : HaarBasis d)
    (V : IncoherentPurity.Adaptive.Unitary d) : H.law.map (fun U => U*V)=H.law := by
  letI : SecondCountableTopology (Matrix (Fin d) (Fin d) ℂ) :=
    inferInstanceAs (SecondCountableTopology (Fin d → Fin d → ℂ))
  letI : SecondCountableTopology (IncoherentPurity.Adaptive.Unitary d) :=
    Topology.IsInducing.subtypeVal.secondCountableTopology
  letI : IsProbabilityMeasure H.law := H.probability
  letI : Measure.IsMulLeftInvariant H.law := ⟨H.invariant⟩
  let K : PositiveCompacts (IncoherentPurity.Adaptive.Unitary d) :=
    ⟨⟨Set.univ,isCompact_univ⟩,by simp⟩
  have hmeas : Measurable (fun U : IncoherentPurity.Adaptive.Unitary d => U*V) := by fun_prop
  letI : IsProbabilityMeasure (H.law.map (fun U => U*V)) :=
    Measure.isProbabilityMeasure_map hmeas.aemeasurable
  have h1 := Measure.haarMeasure_unique H.law K
  have h2 := Measure.haarMeasure_unique (H.law.map (fun U => U*V)) K
  have hK : (K : Set (IncoherentPurity.Adaptive.Unitary d))=Set.univ := rfl
  rw [hK,measure_univ,one_smul] at h1 h2
  exact h2.trans h1.symm
