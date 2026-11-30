-- Prove2me | solution 1 for UpperTheory.N.cycAt_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:23:41.166186+00:00
-- url     : https://prove2.me/submissions/5ef824d5-a84f-476d-8125-c4ed70464b9e

import Mathlib
import Definitions.hex_9f.hex_9d.Def_Development_AutomorphicArithmetic_ResidueCharacters_InvariantsKilledOverCyclotomicAlt
import Definitions.hex_ec.hex_f4.Def_Development_AutomorphicArithmetic_CyclotomicBounds_FiniteDimensionalRoots
import Definitions.hex_cd.hex_ab.Def_Development_AutomorphicArithmetic_ResidueCharacters_ExistsUnion
import Theorems.hex_d4.hex_c3.Thm_Formalism_MainNotions_TruncatedSeriesCountingIdentities_CoefExt_isGood
import Theorems.hex_cb.hex_4b.Thm_UpperTheory_KStar_Cyc_kw_le_roots


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations
open UpperTheory UpperTheory.N
namespace UpperTheory.N
theorem _root_.solution {D : D7} (i : D.nd.Loc) (h2 : D.nd.l i = 2 → 4 ∣ D.host.condN) : CycAt D.host.condN i :=
  fun w hw C => ⟨h2, Nat.pos_of_ne_zero D.host.toHostRaw.condN_ne_zero,
    UpperTheory.KStar.Cyc.kw_le_roots D.host.toHostRaw (D.nbr i w hw), C.isGood⟩
end UpperTheory.N
