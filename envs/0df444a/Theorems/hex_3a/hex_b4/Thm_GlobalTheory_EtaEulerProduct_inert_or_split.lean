-- Prove2me | Theorems.hex_3a.hex_b4.Thm_GlobalTheory_EtaEulerProduct_inert_or_split
-- name    : GlobalTheory.EtaEulerProduct.inert_or_split
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T13:31:12.085783+00:00
-- url     : https://prove2.me/theorems/3ab4c356-a1b6-556c-b143-6661d6adb60c
-- title:
--   Eta Euler Product: inert or split
-- statement:
--   The Eta Euler Product construction uses the inert or split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HasProdQuadExtLocalEulerFactorInvInv.lean#L88-L204
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/HasProdQuadExtLocalEulerFactorInvInv.lean#L88-L204

import Mathlib
import Definitions.hex_c9.hex_97.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_LocalDualIndex
import Definitions.hex_cb.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSubConjNotMem
import Definitions.hex_c7.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsFieldAdicCompletionTensorOfInert
import Definitions.hex_4f.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_NotIsFieldAdicCompletionTensorOfSplit
import Definitions.hex_93.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadraticUnramifiedIffInertOrSplit
import Definitions.hex_cb.hex_0d.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SumWeightsOverPrimeLeHalfDegree
import Definitions.hex_2e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HasProdQuadExtLocalEulerFactorInvInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaEulerProduct
open scoped TensorProduct Pointwise
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.LocalDualIndex GlobalTheory.SelfDualLatticeCompare
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] [StarRing E]
open scoped TensorProduct Pointwise
open NumberField IsDedekindDomain
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  [StarRing E]

theorem GlobalTheory.EtaEulerProduct.inert_or_split {σ : E →ₐ[F] E} (h : _root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.IsCMExt F E σ)
    (hs : ∀ x : E, star x = σ x) (hE : _root_.Formalism.HermitianLatticesTheory.IsCMUnram E) (v : HeightOneSpectrum (𝓞 F)) :
    (IsField (_root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v ⊗[F] E) ∧ (v.asIdeal.primesOver (𝓞 E)).ncard = 1 ∧
      ∀ P ∈ v.asIdeal.primesOver (𝓞 E), _root_.Formalism.HermitianLatticesTheory.conjIdeal (K := E) P = P ∧
        Ideal.absNorm P = Ideal.absNorm v.asIdeal ^ 2) ∨
    (¬ IsField (_root_.Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Fv F v ⊗[F] E) ∧ (v.asIdeal.primesOver (𝓞 E)).ncard = 2 ∧
      ∀ P ∈ v.asIdeal.primesOver (𝓞 E), _root_.Formalism.HermitianLatticesTheory.conjIdeal (K := E) P ≠ P ∧
        Ideal.absNorm P = Ideal.absNorm v.asIdeal) := by sorry
