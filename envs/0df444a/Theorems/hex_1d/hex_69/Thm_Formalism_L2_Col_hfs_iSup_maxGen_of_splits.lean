-- Prove2me | Theorems.hex_1d.hex_69.Thm_Formalism_L2_Col_hfs_iSup_maxGen_of_splits
-- name    : Formalism.L2.Col.hfs_iSup_maxGen_of_splits
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T10:48:37.548275+00:00
-- url     : https://prove2.me/theorems/1d69a161-4c34-566d-b305-eba39d86030f
-- title:
--   Col: hfs i Sup max Gen of splits
-- statement:
--   The Col construction uses the hfs i Sup max Gen of splits property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSLin.lean#L23-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/HFSLin.lean#L23-L76

import Mathlib
import Definitions.hex_72.hex_ce.Def_Formalism_LocalToGlobal_Columns_HeckeInert
import Definitions.hex_66.hex_41.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_HfsAevalRestrict
import Definitions.hex_d4.hex_6a.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_HFSLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.L2.DIV
open Polynomial Module.End
variable {L W : Type} [Field L] [AddCommGroup W] [Module L W]

theorem Formalism.L2.Col.hfs_iSup_maxGen_of_splits [FiniteDimensional L W] (f : Module.End L W) (hs : (minpoly L f).Splits) :
    ⨆ μ, f.maxGenEigenspace μ = ⊤ := by sorry
