-- Prove2me | Theorems.hex_46.hex_ae.Thm_GlobalTheory_UnipHaar_exists_haar_fundamentalDomain_mass_one
-- name    : GlobalTheory.UnipHaar.exists_haar_fundamentalDomain_mass_one
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:00:58.072459+00:00
-- url     : https://prove2.me/theorems/46aee5bc-5c28-572c-9b63-e28614ea5335
-- title:
--   Unip Haar: exists haar fundamental Domain mass one
-- statement:
--   The Unip Haar construction uses the exists haar fundamental Domain mass one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnipotentHaarDomain.lean#L40-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUnipotentHaarDomain.lean#L40-L106

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_20.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_Idem3
import Definitions.hex_68.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsotropicUnipotentRadicalsRationalCocompact
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_84.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiscreteTopologyRationalUnitary
import Definitions.hex_b2.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianDetNeZeroStatement
import Definitions.hex_e7.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianAdjointInvolutionStatement
import Definitions.hex_2a.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneOrthogonalIdempotentsStatement
import Definitions.hex_de.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMemIffWeightRaisingStatement
import Definitions.hex_2d.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentHaarDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.UnipHaar
open GlobalTheory.Mem.UnipCocompact

theorem GlobalTheory.UnipHaar.exists_haar_fundamentalDomain_mass_one : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d₁ : ℕ) (W : Spc F E n) (W₁ : Spc F E d₁) (H' : Plane E n d₁) (i₀ i₁ r s r₁ s₁ : ℕ), B.IsGood σ → W.IsSkew σ B r s → W₁.IsSkew σ B r₁ s₁ → H'.IsAdapted σ B W W₁ i₀ i₁ → ∃ (μ : Measure (unip σ W H')) (𝓕 : Set (unip σ W H')), μ.IsHaarMeasure ∧ IsFundamentalDomain ((ratU σ W.J).subgroupOf (unip σ W H')) 𝓕 μ ∧ μ 𝓕 = 1 := by sorry
