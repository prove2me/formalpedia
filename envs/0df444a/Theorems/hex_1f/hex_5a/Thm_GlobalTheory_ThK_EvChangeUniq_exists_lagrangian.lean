-- Prove2me | Theorems.hex_1f.hex_5a.Thm_GlobalTheory_ThK_EvChangeUniq_exists_lagrangian
-- name    : GlobalTheory.ThK.EvChangeUniq.exists_lagrangian
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T16:36:33.521849+00:00
-- url     : https://prove2.me/theorems/1f5a21a2-22cd-5e55-981b-0b7142176dfe
-- title:
--   Ev Change Uniq: exists lagrangian
-- statement:
--   The Ev Change Uniq construction uses the exists lagrangian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairEvaluationSelfLinear.lean#L43-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairEvaluationSelfLinear.lean#L43-L79

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_35.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerSkewPlaneUniqueDual
import Definitions.hex_b5.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerInvariantFunctionalsLagrangian
import Definitions.hex_86.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairEvaluationSelfLinear
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EvChangeUniq

theorem GlobalTheory.ThK.EvChangeUniq.exists_lagrangian {F R κ V : Type} [Field F] [CommRing R] [Algebra F R] [AddCommGroup V] [Module F V] [Fintype κ]
    [FiniteDimensional F V] (hV : Module.finrank F V = Fintype.card κ + Fintype.card κ)
    (h : Function.Injective (algebraMap F R)) (c c₁ : V →ₗ[F] ((κ → R) × (κ → R)))
    (hc : ∀ x, ∃ w, c x = ratInc F R κ w) (hc₁ : ∀ x, ∃ w, c₁ x = ratInc F R κ w)
    (hi : Function.Injective c) (hi₁ : Function.Injective c₁)
    (hf : ∀ x y, (c x).1 ⬝ᵥ (c y).2 - (c y).1 ⬝ᵥ (c x).2 = (c₁ x).1 ⬝ᵥ (c₁ y).2 - (c₁ y).1 ⬝ᵥ (c₁ x).2) :
    ∃ L : Submodule F ((κ → F) × (κ → F)), (∀ a ∈ L, ∀ b ∈ L, a.1 ⬝ᵥ b.2 = b.1 ⬝ᵥ a.2) ∧
      Module.finrank F L = Fintype.card κ ∧ ∀ w ∈ L, ∃ x, ratInc F R κ w = c x ∧ (c₁ x).1 = 0 := by sorry
