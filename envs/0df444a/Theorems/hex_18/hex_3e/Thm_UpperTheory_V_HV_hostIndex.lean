-- Prove2me | Theorems.hex_18.hex_3e.Thm_UpperTheory_V_HV_hostIndex
-- name    : UpperTheory.V.HV.hostIndex
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:24:35.837007+00:00
-- url     : https://prove2.me/theorems/183e4c80-71f6-5ed0-bfb6-c786526ce783
-- title:
--   HV: host Index
-- statement:
--   The HV construction uses the host Index property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/HostIndex.lean#L67-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/HostIndex.lean#L67-L164

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Mathlib
import Definitions.hex_1e.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostIndex
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.hostIndex :
    ∀ h : Host, h.H.index ∣ 2 ^ (h.ex + 2) * h.o ∧ h.H.index ≤ h.N ∧ 16 ∣ h.N ∧ 0 < h.o ∧ h.o ≤ h.q ∧
      (∀ p, p.Prime → (p ∣ h.N ↔ p = 2 ∨ p ∣ h.q ∨ p = h.q1 ∨ p = h.d)) ∧
      (∀ p, p.Prime → p ≠ 2 → p ≠ h.q1 → p ≠ h.d → ordProj[p] h.N = ordProj[p] h.q) ∧ ordProj[h.q1] h.N = h.q1 ∧ ordProj[h.d] h.N = h.d ∧
      ∀ u : (ZMod h.N)ˣ, u ^ (2 ^ (h.ex + 1) * h.o) ∈ h.H := by sorry
