-- Prove2me | Theorems.hex_48.hex_2d.Thm_UpperTheory_V_HV_hostComp
-- name    : UpperTheory.V.HV.hostComp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T13:46:21.983422+00:00
-- url     : https://prove2.me/theorems/482d8e91-db69-543e-bcb4-48cc6464fbff
-- title:
--   HV: host Comp
-- statement:
--   The HV construction uses the host Comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/HostComp.lean#L21-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/HostComp.lean#L21-L81

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_ad.hex_24.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_ProjFacts
import Definitions.hex_51.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompAlg
import Definitions.hex_1e.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostIndex
import Definitions.hex_02.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostComp
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.hostComp :
    ∀ (h : Host) (O : Type) [CommRing O] [IsDomain O] (ψ : DirichletCharacter O h.N), h.IsChar ψ →
      orderOf ψ ∣ 2 ^ (h.ex + 1) * h.o ∧ 0 < orderOf ψ ∧ ∀ r, r.Prime → r ≠ 2 →
        orderOf (comp r ψ) ∣ 2 * h.o ∧ (r ∣ h.q → orderOf (comp r ψ) ∣ h.o) ∧ (¬ r ∣ h.q → comp r ψ ^ 2 = 1) ∧ (¬ r ∣ h.N → comp r ψ = 1) := by sorry
