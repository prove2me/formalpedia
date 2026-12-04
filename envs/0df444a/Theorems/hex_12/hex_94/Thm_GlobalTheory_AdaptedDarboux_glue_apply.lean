-- Prove2me | Theorems.hex_12.hex_94.Thm_GlobalTheory_AdaptedDarboux_glue_apply
-- name    : GlobalTheory.AdaptedDarboux.glue_apply
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T16:34:11.754487+00:00
-- url     : https://prove2.me/theorems/1294a7a8-ed64-595f-9a53-8d2191d2bb03
-- title:
--   Adapted Darboux: glue apply
-- statement:
--   The Adapted Darboux construction uses the glue apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdaptedBasisHermitian.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAdaptedBasisHermitian.lean#L91-L93

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_2e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalDarbouxHermitianTensorAdeles
import Definitions.hex_68.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticFormBaseChangeMatrixStatement
import Definitions.hex_cb.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianBlockDecompositionHyperbolicStatement
import Definitions.hex_60.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairSplittingMatrixStatement
import Definitions.hex_b4.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_QuadraticExtensionSymplecticCoordinatesStatement
import Definitions.hex_89.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdaptedBasisHermitian
import Theorems.hex_f0.hex_e0.Thm_GlobalTheory_KerPow_HasGen_comb
import Theorems.hex_82.hex_66.Thm_GlobalTheory_KerPow_LocGen_comb
import Theorems.hex_9a.hex_55.Thm_GlobalTheory_KuennethOne_glue
import Theorems.hex_c8.hex_7c.Thm_GlobalTheory_SmoothForms_RealPts_glue
import Theorems.hex_4a.hex_f3.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_glue
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
noncomputable section
open GlobalTheory GlobalTheory.AdaptedDarboux
variable {R A : Type} [CommRing R] [CommRing A] [Algebra R A] {n₁ d : ℕ}

theorem GlobalTheory.AdaptedDarboux.glue_apply (e₁ : Matrix (Fin n₁) (Fin d) A ≃ₗ[R] (Fin n₁ × Fin d → R) × (Fin n₁ × Fin d → R))
    (p q : (Fin d → A) ≃ₗ[R] (Fin 2 × Fin d → R)) (z : Matrix (Fin (n₁ + 2)) (Fin d) A) :
    glue e₁ p q z = (comb (e₁ (top z)).1 (q (z (Fin.natAdd n₁ 1))), comb (e₁ (top z)).2 (p (z (Fin.natAdd n₁ 0)))) := by sorry
