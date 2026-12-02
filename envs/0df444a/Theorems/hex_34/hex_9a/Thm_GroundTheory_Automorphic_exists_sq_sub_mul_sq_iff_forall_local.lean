-- Prove2me | Theorems.hex_34.hex_9a.Thm_GroundTheory_Automorphic_exists_sq_sub_mul_sq_iff_forall_local
-- name    : GroundTheory.Automorphic.exists_sq_sub_mul_sq_iff_forall_local
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-02T10:37:22.616161+00:00
-- url     : https://prove2.me/theorems/349a77ee-6965-5478-9ad6-3d00e4497fc7
-- title:
--   Automorphic: exists sq sub mul sq iff forall local
-- statement:
--   The Automorphic construction uses the exists sq sub mul sq iff forall local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianNormLocal.lean#L196-L218
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/AutomorphicForms/HermitianNormLocal.lean#L196-L218

import Mathlib
import Definitions.hex_8c.hex_82.Def_GroundTheory_GlobalFields_HasseNorm
import Definitions.hex_4c.hex_9d.Def_GroundTheory_AutomorphicForms_HermitianNormLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Automorphic
open Module TensorProduct
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.Global.SemiLocal Filter
universe u
variable {L : Type u} [Field L] [NumberField L]

theorem GroundTheory.Automorphic.exists_sq_sub_mul_sq_iff_forall_local {d β : L} (hd : ∀ r : L, r ^ 2 ≠ d) (hβ : β ≠ 0) :
    (∃ x y : L, x ^ 2 - d * y ^ 2 = β) ↔
      (∀ w : HeightOneSpectrum (𝓞 L), ∃ x y : w.adicCompletion L,
          x ^ 2 - algebraMap L _ d * y ^ 2 = algebraMap L _ β) ∧
        ∀ w : InfinitePlace L, ∃ x y : w.Completion,
          x ^ 2 - algebraMap L _ d * y ^ 2 = algebraMap L _ β := by sorry
