-- Prove2me | Theorems.hex_3a.hex_0e.Thm_GlobalTheory_Shin_NrmBasic_fixed_iff
-- name    : GlobalTheory.Shin.NrmBasic.fixed_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T12:11:18.026597+00:00
-- url     : https://prove2.me/theorems/3a0e1404-b584-4bc7-9a29-137f3eee0fe7
-- title:
--   Nrm Basic: fixed iff
-- statement:
--   The Nrm Basic construction uses the fixed iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTwistedNormGLBasicProperties.lean#L62-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GaloisTwistedNormGLBasicProperties.lean#L62-L89

import Definitions.hex_70.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_OrthSubrepresentation
import Definitions.hex_c5.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisTwistedNormGLBasicProperties
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial GlobalTheory.CuspGL GlobalTheory.BI GlobalTheory.Shin SemidirectProduct
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.Shin GlobalTheory.Shin.NrmBasic
variable {F F' : Type} [Field F] [Field F'] [Algebra F F'] [Finite F']

theorem GlobalTheory.Shin.NrmBasic.fixed_iff (s : F' ≃ₐ[F] F') (hs : ∀ t : F' ≃ₐ[F] F', t ∈ Subgroup.zpowers s) (x : F') :
    s x = x ↔ x ∈ Set.range (algebraMap F F') := by sorry
