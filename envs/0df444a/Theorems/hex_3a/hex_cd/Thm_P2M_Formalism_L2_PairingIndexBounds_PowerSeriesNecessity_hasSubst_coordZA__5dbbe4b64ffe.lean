-- Prove2me | Theorems.hex_3a.hex_cd.Thm_P2M_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_hasSubst_coordZA__5dbbe4b64ffe
-- name    : P2M_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_hasSubst_coordZA__5dbbe4b64ffe
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T11:52:27.459776+00:00
-- url     : https://prove2.me/theorems/3acd07fc-1ec9-57b8-bf00-df1be503f88d
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Power Series Necessity has Subst coord ZA  5dbbe4b64ffe: P2 M Formalism L2 Pairing Index Bounds Power Series Necessity has Subst coord ZA  5dbbe4b64ffe
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Power Series Necessity has Subst coord ZA  5dbbe4b64ffe construction uses the P2 M Formalism L2 Pairing Index Bounds Power Series Necessity has Subst coord ZA  5dbbe4b64ffe property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/AdmRed.lean#L92-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/AdmRed.lean#L92-L95

import Definitions.hex_b9.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_RepRed
import Definitions.hex_6c.hex_89.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_AdmRed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
variable {p : ℕ} [Fact p.Prime]

theorem P2M_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_hasSubst_coordZA__5dbbe4b64ffe (X : Sys p) (Kc : Type) [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] (j : ℕ) :
    MvPowerSeries.HasSubst (X.coordZA Kc j) := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«PowerSeriesNecessity».«hasSubst_coordZA'» := P2M_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_hasSubst_coordZA__5dbbe4b64ffe
