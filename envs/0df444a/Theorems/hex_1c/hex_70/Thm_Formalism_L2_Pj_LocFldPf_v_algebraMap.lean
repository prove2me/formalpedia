-- Prove2me | Theorems.hex_1c.hex_70.Thm_Formalism_L2_Pj_LocFldPf_v_algebraMap
-- name    : Formalism.L2.Pj.LocFldPf.v_algebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T11:51:09.052473+00:00
-- url     : https://prove2.me/theorems/1c70b631-af4c-5190-a1c7-5ddc3d125bcc
-- title:
--   Loc Fld Pf: v algebra Map
-- statement:
--   The Loc Fld Pf construction uses the v algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LocFld.lean#L27-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/LocFld.lean#L27-L28

import Definitions.hex_d4.hex_fd.Def_Formalism_LocalToGlobal_ProjectiveLattices_IntAllProof
import Definitions.hex_1f.hex_92.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocFld
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open IsDedekindDomain NumberField HeightOneSpectrum Filter
open scoped WithZero Topology
open Formalism.L2.Pj.LocFldPf
variable {R : Type} [CommRing R] [IsDedekindDomain R] {L : Type} [Field L] [Algebra R L]
  [IsFractionRing R L] (w : HeightOneSpectrum R)
local notation "Lw" => adicCompletion L w
local notation "Ow" => adicCompletionIntegers L w

theorem Formalism.L2.Pj.LocFldPf.v_algebraMap (l : L) : Valued.v (algebraMap L Lw l) = w.valuation L l := by sorry
