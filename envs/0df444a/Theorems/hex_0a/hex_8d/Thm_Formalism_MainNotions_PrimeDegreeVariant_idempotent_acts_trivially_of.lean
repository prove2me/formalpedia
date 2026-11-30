-- Prove2me | Theorems.hex_0a.hex_8d.Thm_Formalism_MainNotions_PrimeDegreeVariant_idempotent_acts_trivially_of
-- name    : Formalism.MainNotions.PrimeDegreeVariant.idempotent_acts_trivially_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T05:38:12.491054+00:00
-- url     : https://prove2.me/theorems/0a8d28fd-5504-4943-9225-ade729e838a8
-- title:
--   Prime Degree Variant: idempotent acts trivially of
-- statement:
--   The Prime Degree Variant construction uses the idempotent acts trivially of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L930-L960
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/PrimeDegreeVariant.lean#L930-L960

import Mathlib
import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_3e.hex_dd.Def_Formalism_LocalRingCardinality_DataKap
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_6f.hex_90.Def_Formalism_CyclotomicNorms_NonsquarefreeBounds_NonsquarefreeMonicBoundHolds
import Definitions.hex_a8.hex_ba.Def_Formalism_SharpRestriction_Divisibility_PrimeDegreeVariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.PrimeDegreeVariant
open Formalism.BasicNotions MvPolynomial
open NumberField IsDedekindDomain
attribute [local instance] finiteLevelGroupFintype
attribute [instance] GSp.nacg GSp.ips GSp.fd
attribute [instance] Prov.nacgEE Prov.ipsEE Prov.fdEE
variable {D : D7} {X : BaseLevelRowSide D}
attribute [local instance] Formalism.MainNotions.PrimeDegreeVariant.factG
attribute [local instance] Formalism.MainNotions.PrimeDegreeVariant.neZeroG
open Ten

theorem Formalism.MainNotions.PrimeDegreeVariant.idempotent_acts_trivially_of (Y : Prov D X) (hE : IdempotentGoodTypeCond Y) : ExponentBlockSplitting Y := by sorry
