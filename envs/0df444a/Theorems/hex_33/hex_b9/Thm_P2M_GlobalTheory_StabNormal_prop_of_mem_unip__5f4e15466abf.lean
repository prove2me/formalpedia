-- Prove2me | Theorems.hex_33.hex_b9.Thm_P2M_GlobalTheory_StabNormal_prop_of_mem_unip__5f4e15466abf
-- name    : P2M_GlobalTheory_StabNormal_prop_of_mem_unip__5f4e15466abf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:58:27.296902+00:00
-- url     : https://prove2.me/theorems/33b9fc55-5292-50d6-b0f3-ba1878c9f382
-- title:
--   P2 M Global Theory Stab Normal prop of mem unip  5f4e15466abf: P2 M Global Theory Stab Normal prop of mem unip  5f4e15466abf
-- statement:
--   The P2 M Global Theory Stab Normal prop of mem unip  5f4e15466abf construction uses the P2 M Global Theory Stab Normal prop of mem unip  5f4e15466abf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentNormalizerRational.lean#L42-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentNormalizerRational.lean#L42-L63

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_3c.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryAdelicGroupTopology
import Definitions.hex_07.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainClosure
import Definitions.hex_33.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentNormalizerRational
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
open GlobalTheory GlobalTheory.StabNormal
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_GlobalTheory_StabNormal_prop_of_mem_unip__5f4e15466abf {n n₁ : ℕ} {W : Spc F E n} (H : Plane E n n₁) {u : UA σ W.J} (hu : u ∈ unip σ W H) :
    mat u *ᵥ incV F H.x = incV F H.x ∧
      ∀ z, ∃ a : AE F E, mat u *ᵥ (incM F H.ι *ᵥ z) = incM F H.ι *ᵥ z + a • incV F H.x := by sorry

alias «GlobalTheory».«StabNormal».«prop_of_mem_unip'» := P2M_GlobalTheory_StabNormal_prop_of_mem_unip__5f4e15466abf
