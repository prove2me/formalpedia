-- Prove2me | Theorems.hex_3d.hex_82.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PlaceLogThetaBounds_HostTie_host_heq
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds.HostTie.host_heq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:07:33.498152+00:00
-- url     : https://prove2.me/theorems/3d82da83-260f-5254-abc9-ead08b32254b
-- title:
--   Host Tie: host heq
-- statement:
--   The Host Tie construction uses the host heq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TopPlaceLogTheta.lean#L121-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/DivisorBase/TopPlaceLogTheta.lean#L121-L121

import Mathlib
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_e5.hex_52.Def_Formalism_LocalToGlobal_Divisibility_DivisionHeightBoundStatement
import Definitions.hex_31.hex_e4.Def_Formalism_LocalToGlobal_Divisibility_Numbers
import Definitions.hex_29.hex_90.Def_Formalism_LocalToGlobal_Columns_FiniteSumNonzeroLargeDepth
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_d5.hex_72.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_TopPlaceLogTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds
open NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker
open Formalism.LatticeIndexTer (ph)
variable {D : D7} (N : NumDatum) {X : Fields} (s : Seam D X) (Pr : Primes X)
variable {N s Pr}

theorem GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds.HostTie.host_heq (h : HostTie N s Pr) : HEq N.H D.host.toHostAx := by sorry
