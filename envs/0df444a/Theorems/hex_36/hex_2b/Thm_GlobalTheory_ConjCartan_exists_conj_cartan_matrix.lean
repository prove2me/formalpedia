-- Prove2me | Theorems.hex_36.hex_2b.Thm_GlobalTheory_ConjCartan_exists_conj_cartan_matrix
-- name    : GlobalTheory.ConjCartan.exists_conj_cartan_matrix
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:55:38.082595+00:00
-- url     : https://prove2.me/theorems/362b2c8a-ba78-51c1-91d7-7d0d7a63c3b3
-- title:
--   Conj Cartan: exists conj cartan matrix
-- statement:
--   The Conj Cartan construction uses the exists conj cartan matrix property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanInvolutionSystemsConjArchimedeanUnitary.lean#L18-L104
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CartanInvolutionSystemsConjArchimedeanUnitary.lean#L18-L104

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_fb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanInvolutionConjOfPosDef
import Definitions.hex_1f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasisAdaptedToCartanInvolution
import Definitions.hex_fa.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSupportedAtInfinityAdeleWithComplexComponeStatement
import Definitions.hex_50.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SupportedAtInfinityAdeleEqZeroOfComplexComponentStatement
import Definitions.hex_8f.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealPlaceComponentAdeleConjugationEqComplexConjStatement
import Definitions.hex_92.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartanInvolutionSystemsConjArchimedeanUnitary
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.ConjCartan
open scoped ComplexOrder

theorem GlobalTheory.ConjCartan.exists_conj_cartan_matrix : ∀ (n : ℕ) (M θ₁ θ₂ : Matrix (Fin n) (Fin n) ℂ), Mᴴ = M → IsCartan M θ₁ → IsCartan M θ₂ →
    ∃ u v : Matrix (Fin n) (Fin n) ℂ, u * v = 1 ∧ uᵀ * M * u.map star = M ∧ u * θ₁ = θ₂ * u := by sorry
