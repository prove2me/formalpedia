-- Prove2me | Theorems.hex_37.hex_5e.Thm_Formalism_L2_G_Cmp_natAct_eq
-- name    : Formalism.L2.G.Cmp.natAct_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T04:12:24.771652+00:00
-- url     : https://prove2.me/theorems/375ec9b7-3302-42c2-a8ff-2e4acc77f22f
-- title:
--   Cmp: nat Act eq
-- statement:
--   The Cmp construction uses the nat Act eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MapNatActR.lean#L30-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/ComparisonMaps/MapNatActR.lean#L30-L32

import Definitions.hex_1b.hex_67.Def_Formalism_LocalToGlobal_HermitianForms_IsLocBasis
import Definitions.hex_00.hex_0c.Def_Formalism_SharpRestriction_GrowthBounds_DataG
import Definitions.hex_ef.hex_f6.Def_Formalism_LocalToGlobal_GroupLattices_ComparisonMaps_MapNatActR
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Cmp
open Formalism.MainNotions.G Formalism.L2.Forms MvPolynomial Matrix
variable {p : ℕ} {O Kf : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
  (P : Places p O Kf)

theorem Formalism.L2.G.Cmp.natAct_eq (A : ∀ v, GL (Fin (P.m + 1)) (P.Qq v)) :
    P.natAct A = natActR P Kf (fun v s => gPosGL P v s (A v)) := by sorry
