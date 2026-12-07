-- Prove2me | Theorems.hex_45.hex_2b.Thm_UpperTheory_exists_weilLatticeDatum
-- name    : UpperTheory.exists_weilLatticeDatum
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T01:01:44.327+00:00
-- url     : https://prove2.me/theorems/452bfc46-50de-5b69-b8f4-4d6316933b08
-- title:
--   Upper Theory: exists weil Lattice Datum
-- statement:
--   The Upper Theory construction uses the exists weil Lattice Datum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/ExistsWeilLatticeDatum.lean#L149-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/ThetaParseval/ThetaKernels/ExistsWeilLatticeDatum.lean#L149-L247

import Definitions.hex_46.hex_d2.Def_Development_AutomorphicArithmetic_AdelicQuotients_UnitaryLatticeExistsFrame
import Definitions.hex_30.hex_c0.Def_Development_AutomorphicArithmetic_AdelicQuotients_LatticeOrderExistsInverseOneAddUniformizerSmul
import Definitions.hex_64.hex_31.Def_Development_AutomorphicArithmetic_AdelicQuotients_MemNhdsOneOfCongruenceLatticeOrder
import Definitions.hex_98.hex_4e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_SplitStab
import Definitions.hex_28.hex_ef.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_HalfIndexLattices_IsLatRepL
import Definitions.hex_b0.hex_0e.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ExistsIsotropicSplittingOfTwoMulLe
import Definitions.hex_b3.hex_01.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_InertofProofK
import Definitions.hex_92.hex_f5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ExistsIsotropicSplittingAtInertPrime
import Definitions.hex_79.hex_37.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_ThetaParseval_ThetaKernels_ExistsWeilLatticeDatum
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
open scoped Matrix
open NumberField IsDedekindDomain Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels UpperTheory.TP.BA

theorem UpperTheory.exists_weilLatticeDatum :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (r s r' s' : ℕ), _root_.UpperTheory.TP.W.GoodK σ B → X.IsHerm σ B r s → W.IsSkew σ B r' s' → 2 * n ≤ d → ∀ v : Pl F, ∃ Λ x₁ R ϖ, LatData σ X W v Λ x₁ R ϖ := by sorry
