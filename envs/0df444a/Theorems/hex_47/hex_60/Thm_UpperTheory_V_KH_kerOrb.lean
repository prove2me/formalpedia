-- Prove2me | Theorems.hex_47.hex_60.Thm_UpperTheory_V_KH_kerOrb
-- name    : UpperTheory.V.KH.kerOrb
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T00:24:22.211297+00:00
-- url     : https://prove2.me/theorems/4760006b-f402-5961-89bf-a83069165109
-- title:
--   KH: ker Orb
-- statement:
--   The KH construction uses the ker Orb property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/KerOrb.lean#L5-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/TorsionBoundsChains/KerOrb.lean#L5-L50

import Definitions.hex_dd.hex_4f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_FaceDSingle
import Definitions.hex_20.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_TorsionBoundsChains_KerOrb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory UpperTheory.V.KH

theorem UpperTheory.V.KH.kerOrb :
    ∀ (G X : Type) [Group G] [MulAction G X],
      LinearMap.ker (Finsupp.lmapDomain ℤ ℤ
        (Quotient.mk (MulAction.orbitRel G X) : X → MulAction.orbitRel.Quotient G X)) =
      Representation.Coinvariants.ker (perm G X) := by sorry
