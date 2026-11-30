-- Prove2me | Theorems.hex_00.hex_6b.Thm_Formalism_MainNotions_product_first_zeroth_parts_Unf_Q_dn
-- name    : Formalism.MainNotions.product_first_zeroth_parts.Unf.Q_dn
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T10:38:05.25005+00:00
-- url     : https://prove2.me/theorems/006b4cba-024f-4fce-bb0e-eb5028b1aee4
-- title:
--   Unf: Q dn
-- statement:
--   The Unf construction uses the Q dn property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L145-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GlobalSchurBounds/FiniteModelOfAdmissibleTransports.lean#L145-L160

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
open Formalism.MainNotions.product_first_zeroth_parts.Unf
variable {i : ℕ} {v : (D.mem u).A.vT} (H : Unf D u i v)

theorem Formalism.MainNotions.product_first_zeroth_parts.Unf.Q_dn (s : (D.mem u).A.Fv v → ℂ) {φ : Fn D u i} (hφ : φ ∈ (D.fm u).Fi i) (Λ) {x} (hx : x ≠ 0) :
    H.tx Λ x (∑ g ∈ Finset.univ.filter
        (fun g : Module.Dual ((D.mem u).A.Fv v) ((D.fm u).lk i v (H.cx Λ x)) => g ≠ 0),
      s (g ((D.fm u).te i v (H.cx Λ x))) •
        (D.fm u).dnT i v (H.cx Λ x) g (φ ((D.fm u).dn i v (H.cx Λ x) g))) =
    ∑ f ∈ Finset.univ.filter (fun f => f ≠ 0), s (pair f x) • H.P Λ f φ := by sorry
