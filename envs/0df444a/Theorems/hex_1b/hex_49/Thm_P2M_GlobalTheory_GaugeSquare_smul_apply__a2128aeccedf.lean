-- Prove2me | Theorems.hex_1b.hex_49.Thm_P2M_GlobalTheory_GaugeSquare_smul_apply__a2128aeccedf
-- name    : P2M_GlobalTheory_GaugeSquare_smul_apply__a2128aeccedf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T12:39:58.702285+00:00
-- url     : https://prove2.me/theorems/1b49b1aa-2973-5d2e-9c9b-cbd5962f3fe9
-- title:
--   P2 M Global Theory Gauge Square smul apply  a2128aeccedf: P2 M Global Theory Gauge Square smul apply  a2128aeccedf
-- statement:
--   The P2 M Global Theory Gauge Square smul apply  a2128aeccedf construction uses the P2 M Global Theory Gauge Square smul apply  a2128aeccedf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryStabilizerMeasureIndependentOfPath.lean#L194-L195
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/UnitaryStabilizerMeasureIndependentOfPath.lean#L194-L195

import Mathlib
import Definitions.hex_cb.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_T2SpaceNumberFieldInfiniteAdeles
import Definitions.hex_ad.hex_03.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerAnisotropicVectorEquivComplemen
import Definitions.hex_89.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableSetOrbitExistsMeasurableSection
import Definitions.hex_b4.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StdHermitianFibreMeasureInvariantOrbitFiniteNonzStatement
import Definitions.hex_ae.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueStdHermitianFibreProductOfRankGeThreStatement
import Definitions.hex_b5.hex_33.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AdelicTwoStepMeasureOrthogonalBasesPlaneCompareStatement
import Definitions.hex_ca.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniqueUnitaryTwoStepPairMeasureStatement
import Definitions.hex_6d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnitaryStabilizerMeasureIndependentOfPath
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.GaugeEx
open scoped TensorProduct NNReal ENNReal Matrix
noncomputable section
open GlobalTheory GlobalTheory.GaugeSquare
variable {F E : Type} [Field F] [Field E] [Algebra F E] {σ : E →ₐ[F] E}
  (R : Type) [CommRing R] [Algebra F R]

theorem P2M_GlobalTheory_GaugeSquare_smul_apply__a2128aeccedf {M n : ℕ} {J : Matrix (Fin M) (Fin M) E} (g : HA R σ J)
    (X : Fin n → Fin M → R ⊗[F] E) (a : Fin n) : (g • X) a = mt R g *ᵥ X a := by sorry

alias «GlobalTheory».«GaugeSquare».«smul_apply'» := P2M_GlobalTheory_GaugeSquare_smul_apply__a2128aeccedf
