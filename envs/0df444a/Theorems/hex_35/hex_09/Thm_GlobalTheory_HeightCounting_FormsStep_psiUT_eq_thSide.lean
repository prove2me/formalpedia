-- Prove2me | Theorems.hex_35.hex_09.Thm_GlobalTheory_HeightCounting_FormsStep_psiUT_eq_thSide
-- name    : GlobalTheory.HeightCounting.FormsStep.psiUT_eq_thSide
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T02:31:04.281734+00:00
-- url     : https://prove2.me/theorems/3509c4b3-6fa2-583c-93a3-fd23fd9da35c
-- title:
--   Forms Step: psi UT eq th Side
-- statement:
--   The Forms Step construction uses the psi UT eq th Side property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenericUnipotentCharacterAtSideEqThetaSide.lean#L39-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/GenericUnipotentCharacterAtSideEqThetaSide.lean#L39-L60

import Mathlib
import Definitions.hex_92.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExponentAndTwistData
import Definitions.hex_48.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericUnipotentCharacterAtSideEqThetaSide
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep NumberField IsDedekindDomain Polynomial
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FormsStep

theorem GlobalTheory.HeightCounting.FormsStep.psiUT_eq_thSide : ∀ (D : D7) (S : RatDat D.ntw) (In : RatIn D S) (T : TwR D.LL0 D.nd),
    (∀ x : D.LL0, star (x : D.what₂.LL) ∈ D.LL0) →
    (∀ i b (u : Formalism.IndefR.NX.U D.nd), psiUT D T In.θ i b u = psiUOf D.nd (NX.xiRed D)
      (thSide D.host.g (fun k => (Units.map (readT D T i true).toMonoidHom).comp (In.θ k)) b) u) ∧
    (2 ≤ D.R.r → ∀ i k, (Units.map (readT D T i true).toMonoidHom).comp (In.θ k) ≠ 1) := by sorry
