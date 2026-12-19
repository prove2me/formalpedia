-- Prove2me | Theorems.hex_30.hex_bd.Thm_GlobalTheory_RecConj_apply_root
-- name    : GlobalTheory.RecConj.apply_root
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-18T18:59:44.016022+00:00
-- url     : https://prove2.me/theorems/30bd63c1-508a-5f1e-8184-f9b77e6ff763
-- title:
--   Rec Conj: apply root
-- statement:
--   The Rec Conj construction uses the apply root property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RecipConj.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/RecipConj.lean#L13-L17

import Mathlib
import Definitions.hex_92.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTLawAt
import Definitions.hex_ea.hex_7a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EeProd
import Definitions.hex_3b.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_Foundations_KumValUnique
import Definitions.hex_c1.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KummerCochainEqDlogExplicitReciprocityStatement
import Definitions.hex_96.hex_41.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RecipConj
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_6d.hex_ee.Thm_GlobalTheory_ChosenPrimes_apply_root
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2 GlobalTheory.KZ
open scoped Matrix
open GlobalTheory GlobalTheory.RecConj
open Polynomial

theorem GlobalTheory.RecConj.apply_root {Ω : Type} [Field Ω] [Algebra ℚ Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime] {m : ℕ} (s : G ℚ Ω)
    {t : Ω} (ht : t ^ (l ^ m) = 1) : s t = t ^ (cycMod ℚ Ω l m s : ZMod (l ^ m)).val := by sorry
