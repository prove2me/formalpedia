-- Prove2me | Theorems.hex_09.hex_f3.Thm_Formalism_MainNotions_product_first_zeroth_parts_T_into
-- name    : Formalism.MainNotions.product_first_zeroth_parts.T_into
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:07:04.484928+00:00
-- url     : https://prove2.me/theorems/09f3343b-9ccb-58be-9d95-9d58d8a54af6
-- title:
--   product first zeroth parts: T into
-- statement:
--   The product first zeroth parts construction uses the T into property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L1087-L1107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L1087-L1107

import Definitions.hex_1a.hex_f4.Def_Formalism_SharpRestriction_GlobalSchurBounds_ProductFirstZerothParts
import Definitions.hex_7f.hex_c9.Def_Formalism_LogVandermondeBounds_HookGammaAmgmMultinomialBounds
import Definitions.hex_31.hex_02.Def_Formalism_GL3MeanSquares_PrimeOrderRamificationResults
import Definitions.hex_a8.hex_3f.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_OrthSum
import Definitions.hex_e2.hex_e2.Def_Formalism_LocalRingCardinality_Lemmas
import Definitions.hex_aa.hex_da.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Pc
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.product_first_zeroth_parts
open Formalism.BasicNotions Classical NumberField
open Formalism.LogVandermondeBounds.product_first_zeroth_parts (pair opU opD nmV nmP trV trP opGs opGsStar opFF diaP diaV)
variable (D : D7) (u : D.what₂.Word)
attribute [instance] Unf.LcFin
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
variable {D u}
variable (D u)
attribute [instance] FreeT.XFin FreeT.act
variable {D u}

theorem Formalism.MainNotions.product_first_zeroth_parts.T_into {j : ℕ} {w : D.what₂.places.Pl} {BV : Finset (D.mem u).A.vT → Submodule (Ow D w) (Vl D u j)}
    (hB : IsBfam D u j w BV) : ∀ l : List (D.mem u).A.vT, l.Nodup → ∀ V : Finset (D.mem u).A.vT,
      (∀ v ∈ l, v ∈ V ∧ (D.fm u).tauOf w v ∉ tops D) →
      Into D u w (fun φ => tpow D u ((l.map (fun v => 2 * Wt D u ((D.fm u).tauOf w v) + D.R.t)).sum) • φ)
        (BV V) (BV (V \ l.toFinset)) := by sorry
