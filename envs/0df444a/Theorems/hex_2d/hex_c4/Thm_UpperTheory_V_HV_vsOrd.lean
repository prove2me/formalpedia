-- Prove2me | Theorems.hex_2d.hex_c4.Thm_UpperTheory_V_HV_vsOrd
-- name    : UpperTheory.V.HV.vsOrd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T14:18:12.124596+00:00
-- url     : https://prove2.me/theorems/2dc4a2b4-28e2-5241-a53a-1bd334cdaf77
-- title:
--   HV: vs Ord
-- statement:
--   The HV construction uses the vs Ord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/PowTotientConductor.lean#L26-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeightAndVanishing/PowTotientConductor.lean#L26-L48

import Definitions.hex_0c.hex_a7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_LayerLe
import Definitions.hex_02.hex_e5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_HostComp
import Definitions.hex_29.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CmDatumCharTwoAdicOrderBounds
import Definitions.hex_2b.hex_94.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompCond
import Definitions.hex_51.hex_f5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_CompAlg
import Definitions.hex_2a.hex_b5.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeightAndVanishing_PowTotientConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual Formalism.HC ReciprocityTheory.Gal Formalism.GaloisCohomology UpperTheory.V UpperTheory.V.Base UpperTheory.Top UpperTheory.V.HV

theorem UpperTheory.V.HV.vsOrd :
    ∀ (h : Host) (O : Type) [CommRing O] [IsDomain O] (ψ : DirichletCharacter O h.N), h.IsChar ψ → ∀ l, l.Prime → l ≠ 2 → 2 ^ c2 ψ < h.R1 l ψ →
      orderOf ψ ≤ 2 * h.o * (16 * h.o * (l * h.q) ^ 2 * l ^ (2 * Nat.totient (4 * h.o))) := by sorry
