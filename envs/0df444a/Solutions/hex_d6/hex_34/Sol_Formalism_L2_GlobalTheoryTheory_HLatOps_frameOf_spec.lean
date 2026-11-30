-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.HLatOps.frameOf_spec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T05:01:01.364186+00:00
-- url     : https://prove2.me/submissions/3d40c2f9-a148-4c39-853a-f308a3f4e6f4

import Definitions.hex_55.hex_df.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOps
import Definitions.hex_92.hex_96.Def_Formalism_HarderNarasimhan_ShiftInvariance
import Definitions.hex_db.hex_35.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_ExistsNsmulMem
import Definitions.hex_28.hex_fe.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_TruncatedLatticeHolds
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Theorems.hex_bc.hex_80.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_exists_frame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.HLatOps
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory
namespace Formalism.L2.GlobalTheoryTheory.HLatOps
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] {G : Matrix ι ι ℂ} (hG : G.PosDef) :
    IsUnit (frameOf G).det ∧ ((frameOf G)⁻¹).conjTranspose * (frameOf G)⁻¹ = G := by
  have h := exists_frame hG
  have hspec := Classical.choose_spec h
  unfold frameOf
  rw [dif_pos h]
  refine ⟨Matrix.isUnit_nonsing_inv_det _ hspec.1, ?_⟩
  rw [Matrix.nonsing_inv_nonsing_inv _ hspec.1]
  exact hspec.2
end Formalism.L2.GlobalTheoryTheory.HLatOps
