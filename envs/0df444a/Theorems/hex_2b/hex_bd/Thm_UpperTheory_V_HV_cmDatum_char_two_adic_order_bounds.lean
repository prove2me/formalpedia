-- Prove2me | Theorems.hex_2b.hex_bd.Thm_UpperTheory_V_HV_cmDatum_char_two_adic_order_bounds
-- name    : UpperTheory.V.HV.cmDatum_char_two_adic_order_bounds
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T14:01:54.963193+00:00
-- url     : https://prove2.me/theorems/2bbdcccb-09d5-5e6c-b0ad-a4e761616abc
-- title:
--   HV: cm Datum char two adic order bounds
-- statement:
--   The HV construction uses the cm Datum char two adic order bounds property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/CmDatumCharTwoAdicOrderBounds.lean#L61-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/CmDatumCharTwoAdicOrderBounds.lean#L61-L115

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_cc.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_OrdProjNDvd
import Definitions.hex_8e.hex_e1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostSb
import Definitions.hex_29.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CmDatumCharTwoAdicOrderBounds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.cmDatum_char_two_adic_order_bounds :
    ∀ (h : Host) (O : Type) [CommRing O] [IsDomain O] (ψ : DirichletCharacter O h.N), h.IsChar ψ → ∀ l, l.Prime → l ≠ 2 →
      0 < f0 l ψ ∧ 2 ≤ n0 l ψ ∧ 2 ^ n0 l ψ < l ^ Nat.totient (4 * h.o) ∧ h.R1 l ψ ≤ 16 * h.o * (l * h.q) ^ 2 * l ^ (2 * Nat.totient (4 * h.o)) ∧
      (h.R1 l ψ ≤ 2 ^ c2 ψ → 12 ≤ c2 ψ ∧ ∀ v ∈ Tb l ψ, 8 * h.o * v ^ 2 < 2 ^ c2 ψ) := by sorry
