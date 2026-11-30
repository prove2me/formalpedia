-- Prove2me | Theorems.hex_07.hex_d7.Thm_P2M_Formalism_BasicNotions_Examples__NZ_bV_spec_145da077a4f7
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_bV_spec_145da077a4f7
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T04:06:22.652605+00:00
-- url     : https://prove2.me/theorems/07d7b2d6-6288-4ad3-96f1-a7c4b9d1da53
-- title:
--   P2 M Formalism Basic Notions Examples  NZ b V spec 145da077a4f7: P2 M Formalism Basic Notions Examples  NZ b V spec 145da077a4f7
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ b V spec 145da077a4f7 construction uses the P2 M Formalism Basic Notions Examples  NZ b V spec 145da077a4f7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevC.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevC.lean#L57-L59

import Definitions.hex_24.hex_af.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevB
import Definitions.hex_78.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_Cartan
import Definitions.hex_0d.hex_22.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_WeylDim
import Definitions.hex_51.hex_0f.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_SpanTopOf
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_75.hex_e0.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Examples₂ Formalism.BasicNotions.Examples₂.NZ
open Formalism.GradedWeylDivisibility Formalism.MainNotions.G Formalism.L2.G.Model
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  [CharZero Kf] (P : Places p O Kf)

theorem P2M_Formalism_BasicNotions_Examples__NZ_bV_spec_145da077a4f7 (v : Fin P.nV) (s : Fin (P.n' v)) :
    IsWeightBasis Kf (P.m + 1) (P.m + 1) (nuV P v s) (bV P v s) (fun i => rowWt i.1) := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«bV_spec» := P2M_Formalism_BasicNotions_Examples__NZ_bV_spec_145da077a4f7
