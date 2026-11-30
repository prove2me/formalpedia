-- Prove2me | Theorems.hex_16.hex_f9.Thm_Formalism_MainNotions_PlaneGram_Br_binom_comm
-- name    : Formalism.MainNotions.PlaneGram.Br.binom_comm
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:08:16.88036+00:00
-- url     : https://prove2.me/theorems/16f928a1-df35-4c07-8cf6-da16ff210b05
-- title:
--   Br: binom comm
-- statement:
--   The Br construction uses the binom comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L552-L578
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialOrderSegments/BrData.lean#L552-L578

import Definitions.hex_01.hex_00.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrBase
import Definitions.hex_a3.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_AddMemSupportOfMemSupportCoefOut
import Definitions.hex_80.hex_c2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_Monomial
import Definitions.hex_02.hex_7d.Def_Formalism_SharpRestriction_GrowthBounds_MonomialOrderSegments_BrData
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset
open Formalism Formalism.MainNotions Formalism.MainNotions.PlaneGram
open Formalism.MainNotions.PlaneGram.Br
variable {p : ℕ} {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {r J : ℕ} [NeZero J]
variable (Dt : PlaneGramData.SignedChainData p O r J)

theorem Formalism.MainNotions.PlaneGram.Br.binom_comm (lam : (PlaneGramData.TL J Dt.nL r × Fin r →₀ ℕ) →₀ O) (α : (toData Dt).OL × Fin r →₀ ℕ) :
    binomComb (lam.support.map (eE Dt).toEmbedding)
        (fun m' => algebraMap O (G.KK O) (lam ((eE Dt).symm m'))) (fun x => α x) =
      PlaneGramData.binomCombF (K := G.KK O) lam (α.mapDomain (Prod.map (eO Dt).symm id)) := by sorry
