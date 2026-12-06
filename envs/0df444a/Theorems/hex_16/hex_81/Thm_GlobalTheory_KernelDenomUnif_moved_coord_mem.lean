-- Prove2me | Theorems.hex_16.hex_81.Thm_GlobalTheory_KernelDenomUnif_moved_coord_mem
-- name    : GlobalTheory.KernelDenomUnif.moved_coord_mem
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:21:41.183274+00:00
-- url     : https://prove2.me/theorems/168161fb-9704-5462-83b4-1e1e75f0537f
-- title:
--   Kernel Denom Unif: moved coord mem
-- statement:
--   The Kernel Denom Unif construction uses the moved coord mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneThetaLift.lean#L64-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairAdaptedPlaneThetaLift.lean#L64-L133

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_48.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenRelationModelsMatrixSet
import Definitions.hex_5d.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzFixedBySmallHeisenbergLattice
import Definitions.hex_c3.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsScaleMovedHeisenbergLatticePolynomialHeigh
import Definitions.hex_6d.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualUniformDenominator
import Definitions.hex_1d.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepRationalSupportCommonDenominator
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_ab.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairAdaptedPlaneThetaLift
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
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
open GlobalTheory GlobalTheory.KernelDenomUnif

theorem GlobalTheory.KernelDenomUnif.moved_coord_mem {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n d : ℕ} {κ : Type}
    [Fintype κ] [DecidableEq κ] (e : Matrix (Fin n) (Fin d) (AF F ⊗[F] E) ≃ₗ[AF F] (κ → AF F) × (κ → AF F)) (N₀ : ℕ)
    (G : GL (Fin n) (AF F ⊗[F] E)) (H : GL (Fin d) (AF F ⊗[F] E)) (m₁ m₂ D₀ : ℕ)
    (h1 : ∀ i j : κ,
        GlobalTheory.FinSupp.FinDiv F N₀ ((m₁ : AF F) *
          (e (((G⁻¹ : GL (Fin n) (AF F ⊗[F] E)) : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) * e.symm (0, Pi.single i 1) *
            (((H⁻¹ : GL (Fin d) (AF F ⊗[F] E)) : Matrix (Fin d) (Fin d) (AF F ⊗[F] E)))ᵀ)).1 j) ∧
        GlobalTheory.FinSupp.FinDiv F N₀ ((m₁ : AF F) *
          (e (((G⁻¹ : GL (Fin n) (AF F ⊗[F] E)) : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) * e.symm (0, Pi.single i 1) *
            (((H⁻¹ : GL (Fin d) (AF F ⊗[F] E)) : Matrix (Fin d) (Fin d) (AF F ⊗[F] E)))ᵀ)).2 j))
    (h2 : ∀ i j : κ,
        GlobalTheory.FinSupp.FinDiv F N₀ ((m₂ : AF F) *
          (e (((G⁻¹ : GL (Fin n) (AF F ⊗[F] E)) : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) * e.symm (Pi.single i 1, 0) *
            (((H⁻¹ : GL (Fin d) (AF F ⊗[F] E)) : Matrix (Fin d) (Fin d) (AF F ⊗[F] E)))ᵀ)).1 j) ∧
        GlobalTheory.FinSupp.FinDiv F N₀ ((m₂ : AF F) *
          (e (((G⁻¹ : GL (Fin n) (AF F ⊗[F] E)) : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) * e.symm (Pi.single i 1, 0) *
            (((H⁻¹ : GL (Fin d) (AF F ⊗[F] E)) : Matrix (Fin d) (Fin d) (AF F ⊗[F] E)))ᵀ)).2 j))
    (Y Z : κ → F) (hY : ∀ k, IsIntegral ℤ ((D₀ : F) * Y k)) (hZ : ∀ k, IsIntegral ℤ ((D₀ : F) * Z k)) :
    ∀ j, (e (((G⁻¹ : GL (Fin n) (AF F ⊗[F] E)) : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) *
        (pairA F 0 (((m₁ * m₂ * D₀ : ℕ) : Af F)) • e.symm (fun k => algebraMap F (AF F) (Y k), fun k => algebraMap F (AF F) (Z k))) *
        (((H⁻¹ : GL (Fin d) (AF F ⊗[F] E)) : Matrix (Fin d) (Fin d) (AF F ⊗[F] E)))ᵀ)).1 j ∈ finDivSub F N₀ ∧
      (e (((G⁻¹ : GL (Fin n) (AF F ⊗[F] E)) : Matrix (Fin n) (Fin n) (AF F ⊗[F] E)) *
        (pairA F 0 (((m₁ * m₂ * D₀ : ℕ) : Af F)) • e.symm (fun k => algebraMap F (AF F) (Y k), fun k => algebraMap F (AF F) (Z k))) *
        (((H⁻¹ : GL (Fin d) (AF F ⊗[F] E)) : Matrix (Fin d) (Fin d) (AF F ⊗[F] E)))ᵀ)).2 j ∈ finDivSub F N₀ := by sorry
