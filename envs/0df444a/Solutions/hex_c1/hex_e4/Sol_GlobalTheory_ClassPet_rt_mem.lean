-- Prove2me | solution 1 for GlobalTheory.ClassPet.rt_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:40:23.265721+00:00
-- url     : https://prove2.me/submissions/bfaf7b37-6832-4e0e-abe4-82c199b774ec

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_0f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RelIndexNeZeroOfCover
import Definitions.hex_d2.hex_43.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LocalisationCoefficientExtensionIsWildInertiaCyc
import Definitions.hex_7b.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteRationalConjMemBoundedCompact
import Definitions.hex_dc.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FiniteIndexConj
import Definitions.hex_84.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumSmallerLevel
import Definitions.hex_d1.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MaxCompactUnitaryConjRelIndexEqStatement
import Definitions.hex_18.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteDoubleCosetsDefiniteUnitaryMaximalLevel
import Definitions.hex_3c.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClassSumEqConstMulPetersson
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_bc.hex_c0.Thm_GlobalTheory_BlockComplement_HasTrace_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
open GlobalTheory GlobalTheory.ClassPet
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ}
variable (a : NG.AlgWt L n) (β : a.W →ₗ⋆[ℂ] a.W →ₗ[ℂ] ℂ)
namespace GlobalTheory.ClassPet
theorem _root_.solution {f : GAf L n → a.W} (hf : f ∈ NG.AFall L n a.ρ) {N N' : ℕ} {h : GAf L n} (hN' : 0 < N')
    (hfN : InvAt N f) (hc : ∀ κ, NG.Cong L n N' κ → NG.Cong L n N (h⁻¹ * κ * h)) :
    NG.rt L n h f ∈ NG.AFall L n a.ρ ∧ InvAt N' (NG.rt L n h f) := by
  have hinv : InvAt N' (NG.rt L n h f) := by
    intro κ hκ g
    show f (g * κ * h) = f (g * h)
    have e := hfN _ (hc κ hκ) (g * h)
    rw [← e]
    congr 1
    group
  refine ⟨⟨fun γ g => ?_, N', hN', hinv⟩, hinv⟩
  show f ((γ : GAf L n) * g * h) = a.ρ γ (f (g * h))
  rw [mul_assoc]
  exact hf.1 γ (g * h)
end GlobalTheory.ClassPet
