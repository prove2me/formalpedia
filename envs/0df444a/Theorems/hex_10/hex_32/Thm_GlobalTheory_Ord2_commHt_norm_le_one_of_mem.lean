-- Prove2me | Theorems.hex_10.hex_32.Thm_GlobalTheory_Ord2_commHt_norm_le_one_of_mem
-- name    : GlobalTheory.Ord2.commHt_norm_le_one_of_mem
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-18T11:24:06.843062+00:00
-- url     : https://prove2.me/theorems/10322505-ed58-5d1a-949e-d9cc3fbd32e0
-- title:
--   Ord2: comm Ht norm le one of mem
-- statement:
--   The Ord2 construction uses the comm Ht norm le one of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeightCommutatorInvariance.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/HeightCommutatorInvariance.lean#L20-L21

import Definitions.hex_cf.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_FinalTheorems
import Definitions.hex_5c.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormAlgebraMapLeOneBis
import Definitions.hex_03.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeightCommutatorInvariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2

theorem GlobalTheory.Ord2.commHt_norm_le_one_of_mem {l : ℕ} [Fact l.Prime] (c : Coef l) (x : Qbar l) (hx : x ∈ c.O) : ‖x‖ ≤ 1 := by sorry
