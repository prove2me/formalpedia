-- Prove2me | Theorems.hex_05.hex_a7.Thm_GlobalTheory_CMGen_exists_extension
-- name    : GlobalTheory.CMGen.exists_extension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:36:19.322021+00:00
-- url     : https://prove2.me/theorems/05a78549-6001-56b3-9dd1-e191035c1ff0
-- title:
--   CMGen: exists extension
-- statement:
--   The CMGen construction uses the exists extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsSqrtTotallyNegative.lean#L22-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ExistsSqrtTotallyNegative.lean#L22-L28

import Mathlib
import Definitions.hex_e1.hex_51.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BaseChangeDefiniteUnitary_20665dd4fcc731d3
import Definitions.hex_74.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsSqrtTotallyNegative
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.UnitaryBC
open scoped ComplexConjugate
open GlobalTheory GlobalTheory.CMGen

theorem GlobalTheory.CMGen.exists_extension (K : Type) [Field K] [NumberField K] (φ : maximalRealSubfield K →+* ℝ) :
    ∃ ψ : K →+* ℂ, ∀ x : maximalRealSubfield K,
      ψ (algebraMap (maximalRealSubfield K) K x) = (φ x : ℂ) := by sorry
