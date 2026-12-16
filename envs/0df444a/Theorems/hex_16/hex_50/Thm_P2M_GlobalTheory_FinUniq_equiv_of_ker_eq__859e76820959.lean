-- Prove2me | Theorems.hex_16.hex_50.Thm_P2M_GlobalTheory_FinUniq_equiv_of_ker_eq__859e76820959
-- name    : P2M_GlobalTheory_FinUniq_equiv_of_ker_eq__859e76820959
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:49:47.986021+00:00
-- url     : https://prove2.me/theorems/16503bb8-6e44-5369-95ea-ada89962b5bf
-- title:
--   P2 M Global Theory Fin Uniq equiv of ker eq  859e76820959: P2 M Global Theory Fin Uniq equiv of ker eq  859e76820959
-- statement:
--   The P2 M Global Theory Fin Uniq equiv of ker eq  859e76820959 construction uses the P2 M Global Theory Fin Uniq equiv of ker eq  859e76820959 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedFiniteMapsRestriction.lean#L249-L273
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedFiniteMapsRestriction.lean#L249-L273

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_82.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationCmExtensionStatement
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondeg
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedFiniteMapsRestriction
import Theorems.hex_0c.hex_55.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_map
import Theorems.hex_37.hex_99.Thm_Formalism_L2_SG_Pf_unitaryCongruence_SB
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_a8.hex_b2.Thm_GlobalTheory_HkB_LocSplit_map
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.FinUniq
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_FinUniq_equiv_of_ker_eq__859e76820959 {κ : Type} [TopologicalSpace κ] {P Q : Type} [AddCommGroup P] [Module ℂ P] [AddCommGroup Q]
    [Module ℂ Q] (p : (κ → ℂ) →ₗ[ℂ] P) (q : (κ → ℂ) →ₗ[ℂ] Q) (hp : (SB κ).map p = ⊤) (hq : (SB κ).map q = ⊤)
    (h : LinearMap.ker p ⊓ SB κ = LinearMap.ker q ⊓ SB κ) : ∃ e : P ≃ₗ[ℂ] Q, ∀ φ ∈ SB κ, q φ = e (p φ) := by sorry

alias «GlobalTheory».«FinUniq».«equiv_of_ker_eq'» := P2M_GlobalTheory_FinUniq_equiv_of_ker_eq__859e76820959
