-- Prove2me | Theorems.hex_1e.hex_40.Thm_GlobalTheory_ConeSlices_cone_slice_schwartz
-- name    : GlobalTheory.ConeSlices.cone_slice_schwartz
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:15:53.504845+00:00
-- url     : https://prove2.me/theorems/1e405a4f-f768-5601-b93c-f4ffbe160405
-- title:
--   Cone Slices: cone slice schwartz
-- statement:
--   The Cone Slices construction uses the cone slice schwartz property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarEigenUnfolding.lean#L20-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarEigenUnfolding.lean#L20-L36

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicSchwartzSpaceOfLevelCompactSchwartz
import Definitions.hex_41.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzDoubleIntegralExistsStatement
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseAStatement
import Definitions.hex_88.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseATwoStatement
import Definitions.hex_32.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseAThree
import Definitions.hex_ea.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarEigenUnfolding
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
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.ConeSlices

theorem GlobalTheory.ConeSlices.cone_slice_schwartz : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (b a' : ℕ) (G : Geo σ (b + 2) a') (G₁ : Geo σ b a')
    (H : Plane E (b + 2) b) (H' : Plane E (b + 2 + a') (b + a')), CfgA B G G₁ H H' →
    ∀ e, IsEv B G.M G₁.M H.ι H'.ι (isoA H H') e → ∀ (K : Subgroup (UA σ G.V.J)) (μK : Measure K) (μ : Measure (AE F E)ˣ), IsStab B K → μK.IsHaarMeasure → μ.IsHaarMeasure →
    ∀ X om om' om₁ om₁', IsTriple B G X om om' → IsTriple B G₁ X om₁ om₁' →
    ∀ Ψ ∈ schA F (Fin (b + 2) × Fin (b + 2 + a')),
      ∀ x : Fin b × Fin (b + a') → AF F, ∃ g : SInf F (Fin b × Fin (b + a')),
        ∀ t, g t = cone B G.M om e K μK μ (shiftA H H') X.ν ((b + 2 - a') / 2) Ψ (x + GlobalTheory.ThetaTransform.embR t) := by sorry
