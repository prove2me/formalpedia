-- Prove2me | Theorems.hex_41.hex_5c.Thm_GlobalTheory_MixXDblUniq_apply_eq_evaluation_zero
-- name    : GlobalTheory.MixXDblUniq.apply_eq_evaluation_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:09:08.575568+00:00
-- url     : https://prove2.me/theorems/415ca3cf-b817-55fb-a19e-cc5d75ecf581
-- title:
--   Mix XDbl Uniq: apply eq evaluation zero
-- statement:
--   The Mix XDbl Uniq construction uses the apply eq evaluation zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictsToAdaptedX.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairRestrictsToAdaptedX.lean#L48-L54

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_7f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalHeisenbergOperatorsLaw
import Definitions.hex_e7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicStoneVonNeumannLagrangianUniquenessStatement
import Definitions.hex_44.hex_06.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairTransferAlongPlaneStatement
import Definitions.hex_2a.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairRestrictsToAdaptedX
import Theorems.hex_43.hex_9d.Thm_Formalism_L2_Col_HiRel_symm
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_41.hex_e0.Thm_GlobalTheory_HeckeParts_CentralRel_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm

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
open GlobalTheory GlobalTheory.MixXDblUniq
open scoped Classical
variable {F : Type} [Field F] [NumberField F] {V V₁ : Type} [AddCommGroup V] [Module (AF F) V] [AddCommGroup V₁]
  [Module (AF F) V₁] {b : V → V → AF F} {b₁ : V₁ → V₁ → AF F} {κ κ₁ : Type} [Fintype κ] [Fintype κ₁]

theorem GlobalTheory.MixXDblUniq.apply_eq_evaluation_zero (D : Darboux b κ) (D₁ : Darboux b₁ κ₁) (ψ : AddChar (AF F) ℂ) (j : V₁ → V)
    (S : ((κ → AF F) → ℂ) →ₗ[ℂ] ((κ₁ → AF F) → ℂ))
    (hS : ∀ z, ∀ Φ ∈ schA F κ, S (D.rho ψ (j z) Φ) = D₁.rho ψ z (S Φ)) (Φ : (κ → AF F) → ℂ) (hΦ : Φ ∈ schA F κ)
    (y : κ₁ → AF F) : S Φ y = ev0 κ₁ (S (D.rho ψ (j (D₁.e.symm (y, 0))) Φ)) := by sorry
