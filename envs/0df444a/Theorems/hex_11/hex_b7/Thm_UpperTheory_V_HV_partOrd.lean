-- Prove2me | Theorems.hex_11.hex_b7.Thm_UpperTheory_V_HV_partOrd
-- name    : UpperTheory.V.HV.partOrd
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T13:20:01.139109+00:00
-- url     : https://prove2.me/theorems/11b78fc2-4220-5e05-aa2f-5899eaf3dcad
-- title:
--   HV: part Ord
-- statement:
--   The HV construction uses the part Ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/PartOrd.lean#L43-L100
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/PartOrd.lean#L43-L100

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_bd.hex_c9.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PartOrd
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a
import Theorems.hex_00.hex_09.Thm_UpperTheory_V_ThmBab_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.partOrd :
    ∀ (Γ : Type) [Group Γ] (l : ℕ), l.Prime → ∀ x : Γ, 0 < orderOf x →
      orderOf (lPart l x) = ordProj[l] (orderOf x) ∧ orderOf (lPrime l x) = ordCompl[l] (orderOf x) ∧ ¬ l ∣ orderOf (lPrime l x) ∧
      lPart l x ∈ Subgroup.zpowers x ∧ lPrime l x ∈ Subgroup.zpowers x ∧ (¬ l ∣ orderOf x → lPart l x = 1 ∧ lPrime l x = x) ∧
      ∀ a b : Γ, Commute a b → a * b = x → ¬ l ∣ orderOf a → (∃ s, b ^ l ^ s = 1) → lPrime l x = a ∧ lPart l x = b := by sorry
