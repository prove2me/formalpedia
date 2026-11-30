-- Prove2me | Theorems.hex_07.hex_9e.Thm_Formalism_IndefR_Heis_HeisG_inv_def
-- name    : Formalism.IndefR.Heis.HeisG.inv_def
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:33:39.416707+00:00
-- url     : https://prove2.me/theorems/079e1376-0051-5102-a06c-6b67050d1991
-- title:
--   Heis G: inv def
-- statement:
--   The Heis G construction uses the inv def property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsWeilDatum.lean#L38-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/IsWeilDatum.lean#L38-L38

import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_9b.hex_da.Def_Formalism_LocalToGlobal_IndefiniteReal_IsWeilDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory
open scoped ENNReal
open Formalism Formalism.IndefR Formalism.IndefR.Heis
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
open Formalism.IndefR.Heis.HeisG
variable {B : M →ₗ[R] M →ₗ[R] R} [Invertible (2 : R)]

theorem Formalism.IndefR.Heis.HeisG.inv_def (x : HeisG B) : x⁻¹ = ⟨-x.w, -x.t⟩ := by sorry
