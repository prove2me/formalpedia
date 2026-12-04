-- Prove2me | Theorems.hex_09.hex_4b.Thm_PositivityTheory_Sph_M2_ZC_relIndex_NA_sq
-- name    : PositivityTheory.Sph.M2.ZC.relIndex_NA_sq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:14:42.27272+00:00
-- url     : https://prove2.me/theorems/094b7155-00b9-5fc9-a03e-7676bb71ad5b
-- title:
--   ZC: rel Index NA sq
-- statement:
--   The ZC construction uses the rel Index NA sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/IndexComapOfCover.lean#L129-L190
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/IndexComapOfCover.lean#L129-L190

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_be.hex_da.Def_Development_WeilBound_ThetaLifts_SphericalLattices_IndexComapOfCover
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2 PositivityTheory.Sph.M2.ZC
open Matrix Formalism.UG
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {ϖ : L} {c : L →+* L} {q : ℕ}

theorem PositivityTheory.Sph.M2.ZC.relIndex_NA_sq (h : IsUnramInv ϖ c q) (m : ℕ) (r : L) (hr : c r = r) :
    (MA m r).relIndex (NA c m) * (MA m r).relIndex (NA c m) = (MA m r).relIndex (MA m (1 : L)) := by sorry
