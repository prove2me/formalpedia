-- Prove2me | Theorems.hex_21.hex_99.Thm_Formalism_IndefR_Seed_Frm_nfScal_patch_zero
-- name    : Formalism.IndefR.Seed.Frm.nfScal_patch_zero
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:15:47.952002+00:00
-- url     : https://prove2.me/theorems/21995e58-4af6-59fd-818b-fa4ca13dbe42
-- title:
--   Frm: nf Scal patch zero
-- statement:
--   The Frm construction uses the nf Scal patch zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/NormalisedAdaptedVectorZero.lean#L168-L178
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/FrameExistence/NormalisedAdaptedVectorZero.lean#L168-L178

import Definitions.hex_11.hex_c7.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_NormalFrame0
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_6f.hex_63.Def_Formalism_LocalRingCardinality_IntCastDvdOfDvdIntegers
import Definitions.hex_cb.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_FrameExistence_NormalisedAdaptedVectorZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Datum Formalism.IndefR.Links
open Formalism.IndefR.Mi IsDedekindDomain NumberField
open Formalism Formalism.IndefR Formalism.IndefR.Seed Formalism.IndefR.Seed.Frm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Seed.Frm.nfScal_patch_zero (κ : ℕ → ℕ → D.host.E) (s : ℕ → D.host.E) (i : ℕ) :
    nfScal (patchK κ) (patchS s) 0 i = if i ≤ D.R.rS then 1 else -(D.sp.T : D.host.E) := by sorry
