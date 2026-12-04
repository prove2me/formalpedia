-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb.partLat_fg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T09:47:17.676152+00:00
-- url     : https://prove2.me/submissions/ce519506-b49d-4db2-a78b-659f7a13dc1b

import Definitions.hex_71.hex_3f.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassage
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_07.hex_41.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_Transfer
import Definitions.hex_b2.hex_dd.Def_Formalism_BranchSandwichDivisors_BranchIsometryProofs_MapScale
import Definitions.hex_0c.hex_80.Def_Lemmata_GeneralBFactThirdAlt_Imports
import Definitions.hex_92.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_DivPassageP
import Theorems.hex_8e.hex_72.Thm_Formalism_L2_GlobalTheoryTheory_DivPassage_LevelAmb_partLat_le
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.DivPassage
open Formalism.L2.Indef
variable {K : Type} [Field K] [NumberField K]
open Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb
variable [StarRing K] {D0 D1 : ℕ} (A : LevelAmb K D0 D1)
namespace Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb
theorem _root_.solution (hL : A.LatG) (e : Matrix (Fin A.Dg) (Fin A.Dg) K) : (A.partLat e).FG := by
  have : IsNoetherian (𝓞 K) A.Rg := isNoetherian_of_fg_of_noetherian A.Rg hL.fg
  exact Submodule.FG.of_le_of_isNoetherian (A.partLat_le e)
end Formalism.L2.GlobalTheoryTheory.DivPassage.LevelAmb
