-- Prove2me | Theorems.hex_1a.hex_a4.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_linSub_zpow_pSer
-- name    : Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.linSub_zpow_pSer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:16:03.976064+00:00
-- url     : https://prove2.me/theorems/1aa41ce0-99d6-53fc-9b68-c22227f7a1cf
-- title:
--   Power Series Necessity: lin Sub zpow p Ser
-- statement:
--   The Power Series Necessity construction uses the lin Sub zpow p Ser property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/IteratedFDerivConstSmul.lean#L76-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/IteratedFDerivConstSmul.lean#L76-L81

import Definitions.hex_d1.hex_8f.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_KerTh
import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_7c.hex_c2.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_IteratedFDerivConstSmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.PowerSeriesNecessity

theorem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.linSub_zpow_pSer (D : D7) {N N' p : ℕ} [Fact p.Prime] (lam : TaylorLogMetric.Qbar →+* ℂ_[p])
    (B : (D.what₂.Tau × Fin N' × Fin N) → (D.what₂.Tau × Fin N' × Fin N) → ℂ_[p]) (e : ℤ) {s : ℂ} (hs : s ∈ TaylorLogMetric.Qbar)
    (G : TaylorLogMetric.VC D N N' → ℂ) :
    Formalism.MainNotions.FormalGroupSystem.linSub B (((p : ℂ_[p]) ^ e) • TaylorLogMetric.pSer D lam (fun z => s * G z)) =
      MvPowerSeries.C ((p : ℂ_[p]) ^ e * TaylorLogMetric.lamC lam s) * Formalism.MainNotions.FormalGroupSystem.linSub B (TaylorLogMetric.pSer D lam G) := by sorry
