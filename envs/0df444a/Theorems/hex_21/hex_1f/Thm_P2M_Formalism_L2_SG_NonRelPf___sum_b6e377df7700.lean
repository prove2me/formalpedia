-- Prove2me | Theorems.hex_21.hex_1f.Thm_P2M_Formalism_L2_SG_NonRelPf___sum_b6e377df7700
-- name    : P2M_Formalism_L2_SG_NonRelPf___sum_b6e377df7700
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T10:19:20.251159+00:00
-- url     : https://prove2.me/theorems/211f72a1-d04d-5065-8009-ff4e4d51e030
-- title:
--   P2 M Formalism L2 SG Non Rel Pf   sum b6e377df7700: P2 M Formalism L2 SG Non Rel Pf   sum b6e377df7700
-- statement:
--   The P2 M Formalism L2 SG Non Rel Pf   sum b6e377df7700 construction uses the P2 M Formalism L2 SG Non Rel Pf   sum b6e377df7700 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/NonRelCharCHolds.lean#L50-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LieAveraging/NonRelCharCHolds.lean#L50-L51

import Mathlib
import Definitions.hex_a8.hex_f2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NilradicalLatticeZMemSpan
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_87.hex_7e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_LiePowRPerp
import Definitions.hex_d5.hex_26.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LieAveraging_NonRelCharCHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp
open Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Vanish2 Formalism.L2.SG.Pf.Level
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NonRelPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)

theorem P2M_Formalism_L2_SG_NonRelPf___sum_b6e377df7700 (v) {ι : Type} (s : Finset ι) (f : ι → D.host.E) : Φ X v (∑ i ∈ s, f i) = ∑ i ∈ s, Φ X v (f i) := by sorry

alias «Formalism».«L2».«SG».«NonRelPf».«Φ_sum» := P2M_Formalism_L2_SG_NonRelPf___sum_b6e377df7700
