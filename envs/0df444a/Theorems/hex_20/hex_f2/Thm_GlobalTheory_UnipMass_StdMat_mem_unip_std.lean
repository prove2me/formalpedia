-- Prove2me | Theorems.hex_20.hex_f2.Thm_GlobalTheory_UnipMass_StdMat_mem_unip_std
-- name    : GlobalTheory.UnipMass.StdMat.mem_unip_std
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T01:18:46.20332+00:00
-- url     : https://prove2.me/theorems/20f262f7-86de-59b6-ae2a-a6ed99b742a5
-- title:
--   Std Mat: mem unip std
-- statement:
--   The Std Mat construction uses the mem unip std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPairDecomposition.lean#L111-L140
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HyperbolicPairDecomposition.lean#L111-L140

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NmatMulVec
import Definitions.hex_b8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HyperbolicPairDecomposition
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.UnipMass
noncomputable section
open GlobalTheory GlobalTheory.UnipMass GlobalTheory.UnipMass.StdMat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnipMass.StdMat.mem_unip_std (σ : E →ₐ[F] E) {d d₁ : ℕ} (W : Spc F E d) (H' : Plane E d d₁) (g : UA σ W.J)
    (hg : g ∈ unip σ W H') :
    mat g *ᵥ incV F H'.x = incV F H'.x ∧
      ∀ z, ∃ a : AE F E, mat g *ᵥ (incM F H'.ι *ᵥ z) = incM F H'.ι *ᵥ z + a • incV F H'.x := by sorry
