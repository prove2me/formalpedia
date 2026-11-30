-- Prove2me | Theorems.hex_18.hex_6d.Thm_GlobalTheory_SnMass_SkewDom_sigma_sigma
-- name    : GlobalTheory.SnMass.SkewDom.sigma_sigma
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T02:01:09.948798+00:00
-- url     : https://prove2.me/theorems/186d3a92-60de-5338-bf26-458865beb011
-- title:
--   Skew Dom: sigma sigma
-- statement:
--   The Skew Dom construction uses the sigma sigma property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ScaledSkewLatticeFundamentalDomainOfImaginaryPar.lean#L15-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ScaledSkewLatticeFundamentalDomainOfImaginaryPar.lean#L15-L19

import Mathlib
import Definitions.hex_21.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ImV
import Definitions.hex_9d.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ScaledSkewLatticeFundamentalDomainOfImaginaryPar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgAlg GlobalTheory.SgGlob GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.SkewVol
open scoped TensorProduct ENNReal nonZeroDivisors Classical
open scoped Pointwise
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.SkewDom

theorem GlobalTheory.SnMass.SkewDom.sigma_sigma {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (x : E) : σ (σ x) = x := by sorry
