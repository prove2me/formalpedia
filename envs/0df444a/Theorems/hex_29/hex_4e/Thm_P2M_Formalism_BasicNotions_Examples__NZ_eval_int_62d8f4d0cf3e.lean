-- Prove2me | Theorems.hex_29.hex_4e.Thm_P2M_Formalism_BasicNotions_Examples__NZ_eval_int_62d8f4d0cf3e
-- name    : P2M_Formalism_BasicNotions_Examples__NZ_eval_int_62d8f4d0cf3e
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T16:27:17.475411+00:00
-- url     : https://prove2.me/theorems/294e2acb-8cd3-5e5f-b2fe-38adc697a60b
-- title:
--   P2 M Formalism Basic Notions Examples  NZ eval int 62d8f4d0cf3e: P2 M Formalism Basic Notions Examples  NZ eval int 62d8f4d0cf3e
-- statement:
--   The P2 M Formalism Basic Notions Examples  NZ eval int 62d8f4d0cf3e construction uses the P2 M Formalism Basic Notions Examples  NZ eval int 62d8f4d0cf3e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevF.lean#L114-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalRingCardinality/SpanPowerMembership/NZLevF.lean#L114-L122

import Definitions.hex_18.hex_5b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevE
import Definitions.hex_ac.hex_11.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevA
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_ae.hex_ff.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_ClsLat
import Definitions.hex_69.hex_e5.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_OperatorsPreserveLattices
import Definitions.hex_d4.hex_8b.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZLevF
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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

theorem P2M_Formalism_BasicNotions_Examples__NZ_eval_int_62d8f4d0cf3e (f : P.Xsp) (hf : f ∈ intP P) : eval (idPt P) f ∈ (algebraMap O Kf).range := by sorry

alias «Formalism».«BasicNotions».«Examples₂».«NZ».«eval_int» := P2M_Formalism_BasicNotions_Examples__NZ_eval_int_62d8f4d0cf3e
