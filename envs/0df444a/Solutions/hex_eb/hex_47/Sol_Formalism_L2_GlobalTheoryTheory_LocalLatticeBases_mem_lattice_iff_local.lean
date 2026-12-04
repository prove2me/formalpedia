-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.mem_lattice_iff_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T20:05:50.044529+00:00
-- url     : https://prove2.me/submissions/9a1604b7-29bd-483f-9735-6133cbd24720

import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
import Definitions.hex_45.hex_c7.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticePropsOfModel
import Definitions.hex_d6.hex_64.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_RamifiedLatticeOfRankSlopeLength
import Definitions.hex_ba.hex_c2.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_SlopeRamifiedInducedPrimeField
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.Col NumberField Module
variable {D : D7} {u : D.what₂.Word}
open Classical Formalism.L2.Forms
variable (Tf : FormsTied D u) (hE : DiamondElementsExist Tf)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (x : ((D.fm u).lat 0).V) : x ∈ ((D.fm u).lat 0).L ↔ ∀ c, t2sQ Tf c ((D.fm u).emb 0 x c) := by
  rw [(Tf.val 0 (Nat.zero_le _)).lat x]
  exact ⟨fun h c w B hB => h w c B hB, fun h w c B hB => h c w B hB⟩
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
