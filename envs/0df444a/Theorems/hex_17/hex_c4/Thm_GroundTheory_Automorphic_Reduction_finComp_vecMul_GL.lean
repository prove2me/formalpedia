-- Prove2me | Theorems.hex_17.hex_c4.Thm_GroundTheory_Automorphic_Reduction_finComp_vecMul_GL
-- name    : GroundTheory.Automorphic.Reduction.finComp_vecMul_GL
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-25T01:06:51.004061+00:00
-- url     : https://prove2.me/theorems/17c431db-246a-4e54-b338-41c99702e809
-- title:
--   Reduction: fin Comp vec Mul GL
-- statement:
--   The Reduction construction uses the fin Comp vec Mul GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionHeight.lean#L109-L114
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/ReductionHeight.lean#L109-L114

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_48.hex_43.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms
import Definitions.hex_81.hex_a8.Def_GroundTheory_AutomorphicForms_ReductionHeight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter Set Matrix
open scoped NumberField.AdeleRing RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.Reduction
variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem GroundTheory.Automorphic.Reduction.finComp_vecMul_GL (v : HeightOneSpectrum (𝓞 K)) (y : Fin n → 𝔸[K])
    (g : AdelicGLn.AdelicGL K n) :
    finComp v (y ᵥ* (g : Matrix (Fin n) (Fin n) 𝔸[K])) =
      finComp v y ᵥ* (finAt v g : Matrix (Fin n) (Fin n) (v.adicCompletion K)) := by sorry
