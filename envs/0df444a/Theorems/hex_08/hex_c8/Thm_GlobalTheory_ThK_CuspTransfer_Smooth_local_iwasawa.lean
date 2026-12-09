-- Prove2me | Theorems.hex_08.hex_c8.Thm_GlobalTheory_ThK_CuspTransfer_Smooth_local_iwasawa
-- name    : GlobalTheory.ThK.CuspTransfer.Smooth.local_iwasawa
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-08T01:31:31.616344+00:00
-- url     : https://prove2.me/theorems/08c831e0-29b9-50ec-b343-c9022652221a
-- title:
--   Smooth: local iwasawa
-- statement:
--   The Smooth construction uses the local iwasawa property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneJacobianIdentity.lean#L236-L278
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SkewPlaneJacobianIdentity.lean#L236-L278

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ca.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPlaneOrthogonalGramRestrictionStatement
import Definitions.hex_44.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsConstAlong
import Definitions.hex_a4.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousToGAd
import Definitions.hex_b3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsInd
import Definitions.hex_b1.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcGASmoothAndRderMem
import Definitions.hex_4c.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeApproximationUpwardIdele
import Definitions.hex_6c.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LineToGAdDerivative
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_39.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoordsSecondKindFormPreservingGroup
import Definitions.hex_55.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryLieAlgebraVectorDecomposition
import Definitions.hex_32.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneStabilizerActionStatement
import Definitions.hex_b5.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLieAlgebraExpGeneratorsStatement
import Definitions.hex_38.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanOrbitExpEigenvectorStatement
import Definitions.hex_a5.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSignatureDiagonalisingBasisStatement
import Definitions.hex_13.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewPlaneJacobianIdentity
import Theorems.hex_a2.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_prod
import Theorems.hex_9a.hex_b7.Thm_Formalism_FourierDecayAlt_P_Mx8_Ent_prod
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory.SiegelSet (IsRealLine)
open GlobalTheory.Orb (archMat IsSmoothRealFam)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CuspTransfer GlobalTheory.ThK.CuspTransfer.Smooth
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
  {n : ℕ} {J : Matrix (Fin n) (Fin n) E}

theorem GlobalTheory.ThK.CuspTransfer.Smooth.local_iwasawa (h : IsCMExt F E σ) (hJ : IsHermND σ J) {x : Fin n → E} (hx : x ≠ 0)
    (hxx : (fun i => σ (x i)) ⬝ᵥ J *ᵥ x = 0) {K' : Subgroup (GAd σ J)} (hK : GlobalTheory.UAut.IsMaxCpt σ J K') (k : GAd σ J)
    {m : ℕ} {u : (Fin m → ℝ) → GAd σ J} (hu : IsSmoothRealFam u) {t₀ : Fin m → ℝ} (h0 : u t₀ = 1) :
    ∃ (d : ℕ) (π κ : Fin d → ℝ → GAd σ J) (s s' : (Fin m → ℝ) → Fin d → ℝ),
      (∀ j, IsRealLine σ J (π j)) ∧ (∀ j, IsRealLine σ J (κ j)) ∧
      (∀ j t, ∃ a : AE F E, (matHom _ σ J (π j t)).1 *ᵥ incV F x = a • incV F x) ∧ (∀ j t, κ j t ∈ K') ∧
      ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s t₀ ∧ ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) s' t₀ ∧
      ∀ᶠ t in 𝓝 t₀, k * u t = (List.ofFn fun j => π j (s t j)).prod * (k * (List.ofFn fun j => κ j (s' t j)).prod) := by sorry
