-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Xi.iwB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T05:02:48.428768+00:00
-- url     : https://prove2.me/submissions/905b0d27-f001-497d-b442-c48b68f1a9df

import Definitions.hex_10.hex_48.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_ExistsKmat
import Definitions.hex_03.hex_8c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TailIntegrals_ProdIicCastLE
import Theorems.hex_72.hex_ee.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_GS_iw_core

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Xi
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B
namespace ReciprocityTheory.ChartRestriction.DS.Xi
theorem _root_.solution : IW := fun k r Y hk hY hiso => by
  obtain ⟨κ, hκ, τ, h1, -, h3, h4⟩ := GS.iw_core Y hk hY hiso
  exact ⟨κ, hκ, τ, h1, h3, h4⟩
end ReciprocityTheory.ChartRestriction.DS.Xi
