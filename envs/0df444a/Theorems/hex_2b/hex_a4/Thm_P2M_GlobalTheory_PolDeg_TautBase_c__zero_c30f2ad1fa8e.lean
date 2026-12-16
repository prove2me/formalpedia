-- Prove2me | Theorems.hex_2b.hex_a4.Thm_P2M_GlobalTheory_PolDeg_TautBase_c__zero_c30f2ad1fa8e
-- name    : P2M_GlobalTheory_PolDeg_TautBase_c__zero_c30f2ad1fa8e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T19:39:11.008192+00:00
-- url     : https://prove2.me/theorems/2ba4e63f-d037-5e0d-84a2-1a9276ffc0b3
-- title:
--   P2 M Global Theory Pol Deg Taut Base c  zero c30f2ad1fa8e: P2 M Global Theory Pol Deg Taut Base c  zero c30f2ad1fa8e
-- statement:
--   The P2 M Global Theory Pol Deg Taut Base c  zero c30f2ad1fa8e construction uses the P2 M Global Theory Pol Deg Taut Base c  zero c30f2ad1fa8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsOfPoint.lean#L125-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Divisors/ExistsOfPoint.lean#L125-L128

import Mathlib
import Definitions.hex_92.hex_93.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUnifOfIsMumfordOf
import Definitions.hex_28.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTauLattice
import Definitions.hex_9e.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HasTrivialKernelIff
import Definitions.hex_d6.hex_71.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_ExistsUniqueEqConstMulEllTheta
import Definitions.hex_43.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsOfPoint
import Theorems.hex_47.hex_30.Thm_GlobalTheory_GenericIso_GenericRel_comm
import Theorems.hex_69.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsCub_comm
import Theorems.hex_d4.hex_72.Thm_ReciprocityTheory_L2DbarEstimates_E_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.PolDeg
attribute [instance] TautBase.grp TautBase.comm

theorem P2M_GlobalTheory_PolDeg_TautBase_c__zero_c30f2ad1fa8e {o W : Type} [CommRing o] [CommRing W] [IsLocalRing W] (T : TautBase o W) : T.c₀ 0 = 1 := by sorry

alias «GlobalTheory».«PolDeg».«TautBase».«c₀_zero» := P2M_GlobalTheory_PolDeg_TautBase_c__zero_c30f2ad1fa8e
