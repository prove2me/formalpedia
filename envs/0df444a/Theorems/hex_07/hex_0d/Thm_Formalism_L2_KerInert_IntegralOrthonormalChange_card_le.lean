-- Prove2me | Theorems.hex_07.hex_0d.Thm_Formalism_L2_KerInert_IntegralOrthonormalChange_card_le
-- name    : Formalism.L2.KerInert.IntegralOrthonormalChange.card_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T06:16:30.204751+00:00
-- url     : https://prove2.me/theorems/070d6532-ac76-590c-85de-790ec5764931
-- title:
--   Integral Orthonormal Change: card le
-- statement:
--   The Integral Orthonormal Change construction uses the card le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntBasis.lean#L190-L203
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/IntBasis.lean#L190-L203

import Definitions.hex_2e.hex_5b.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsBasis
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_28.hex_28.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_OrderOfSignGroupDvdTwo
import Definitions.hex_aa.hex_5a.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_CardTrivialFirstComponent
import Definitions.hex_70.hex_da.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_IsometryLinkageTrivialLevel
import Definitions.hex_20.hex_e2.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IntRing
import Definitions.hex_d4.hex_df.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntBasis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.FrobeniusOrbits
open Formalism.L2.KerInert.IntegralOrthonormalChange
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.KerInert.IntegralOrthonormalChange.card_le (D : D7) {N N' r r' : ℕ} {b : Fin r → Matrix (Fin N') (Fin N) D.host.E}
    {b' : Fin r' → Matrix (Fin N') (Fin N) D.host.E} (A : Fin r → Fin r' → D.host.E)
    (hAK : ∀ i j, A i j ∈ D.host.K) (hli : LinearIndependent D.host.K b') (hb' : ∀ j, b' j = ∑ i, A i j • b i) :
    r' ≤ r := by sorry
