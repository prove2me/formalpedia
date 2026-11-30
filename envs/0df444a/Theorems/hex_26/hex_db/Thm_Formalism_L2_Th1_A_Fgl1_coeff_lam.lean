-- Prove2me | Theorems.hex_26.hex_db.Thm_Formalism_L2_Th1_A_Fgl1_coeff_lam
-- name    : Formalism.L2.Th1.A.Fgl1.coeff_lam
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T19:09:31.318898+00:00
-- url     : https://prove2.me/theorems/26db067b-5ae8-4216-affb-9ea3e2a72c1d
-- title:
--   Fgl1: coeff lam
-- statement:
--   The Fgl1 construction uses the coeff lam property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/FormalGroupEqWSeries.lean#L234-L235
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/WeierstrassTwoTorsion/WeierstrassSubstitution/FormalGroupEqWSeries.lean#L234-L235

import Definitions.hex_31.hex_7c.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_StatementG
import Definitions.hex_9a.hex_d1.Def_Formalism_EllipticTorsion_FormalGroupPointsNoTorsion
import Definitions.hex_f4.hex_2f.Def_Formalism_LocalToGlobal_TorsionIntegrality_WeierstrassTwoTorsion_WeierstrassSubstitution_FormalGroupEqWSeries
import Theorems.hex_a4.hex_dc.Thm_Formalism_ELL_WeierstrassChordSeries_coeff_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u v
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.A
open Formalism.L2.Th1.A.Fgl1
local notation "L" i => MvPowerSeries.coeff (Finsupp.single i 1)
local notation "cc" => MvPowerSeries.constantCoeff
variable {R : Type u} {S : Type v} [CommRing R] [CommRing S] (W : WeierstrassCurve R) (φ : R →+* S)

theorem Formalism.L2.Th1.A.Fgl1.coeff_lam (e : Fin 2 →₀ ℕ) :
    MvPowerSeries.coeff e (lam W) = coeff (e 0 + e 1 + 1) (wSer W) := by sorry
