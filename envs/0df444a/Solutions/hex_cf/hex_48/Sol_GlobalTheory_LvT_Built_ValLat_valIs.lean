-- Prove2me | solution 1 for GlobalTheory.LvT.Built.ValLat.valIs
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:27:19.213056+00:00
-- url     : https://prove2.me/submissions/7a4ff915-3019-45c2-af1e-e8c713819825

import Mathlib
import Definitions.hex_ab.hex_34.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_KerIsTerm
import Definitions.hex_4f.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelChainSharpColumnValuationOfPointKernelLiftL
import Definitions.hex_76.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MemClosureIff
import Definitions.hex_39.hex_90.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsCoordinatesValueLatticesEqWeylLattices
import Theorems.hex_6a.hex_26.Thm_Formalism_L2_Col_Deco_Ok_L_lattice
import Theorems.hex_bb.hex_80.Thm_Formalism_L2_Col_Deco_Ok_Lsh_lattice
import Theorems.hex_87.hex_c2.Thm_Formalism_L2_Col_Deco_Ok_locP_Lsh
import Theorems.hex_dc.hex_f7.Thm_GlobalTheory_LvT_Built_ValLat_exists_sepElt
import Theorems.hex_f5.hex_11.Thm_GlobalTheory_LvT_Built_ValLat_ker_iff
import Theorems.hex_7a.hex_40.Thm_GlobalTheory_LvT_Built_ValLat_valB_iff
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT GlobalTheory.LvT.Built GlobalTheory.LvT.Built.ValLat
open NumberField IsDedekindDomain Matrix Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Forms GlobalTheory.Mem.Col2
open Formalism.MainNotions.product_first_zeroth_parts (Ow blk IntSpan)
variable {D : D7} {u : D.what₂.Word} {B : Built.Dat D u} {i : ℕ} {sp : Split (B.J.A i) B.J.T} {M : PtModel B.ch i}
  (R : B.Real i sp M)
theorem solution (hS : B.Sees) : R.ValIs (coord R hS) where
  dual w hw b d y := by
    have hd := (B.hJ.tied i).ok b d
    obtain ⟨a, ha⟩ := exists_sepElt sp.nonconj
    by_cases hs : B.Z.seenP w = true
    · have := valB_iff R hS hw ∅ (R.pt b d) hd.Lsh_lattice (fun v x => by
        rw [if_pos ⟨hs, Finset.notMem_empty v⟩, hd.locP_Lsh ha (B.pr v)]
        exact R.pt_L b d v x) y
      rw [if_pos hs] at this
      rw [(B.hJ.tied i).Lsh_eq]
      exact this
    · have := valB_iff R hS hw ∅ (R.pt b d) hd.L_lattice (fun v x => by
        rw [if_neg fun h => hs h.1]
        exact ker_iff R b d v x) y
      rw [if_neg hs] at this
      rw [(B.hJ.tied i).Lsh_eq]
      exact this
  ker w hw hs b d y := by
    have := valB_iff R hS hw Finset.univ (R.pt b d) ((B.hJ.tied i).ok b d).L_lattice (fun v x => by
      rw [if_neg fun h => h.2 (Finset.mem_univ v)]
      exact ker_iff R b d v x) y
    rw [if_pos hs] at this
    exact this
