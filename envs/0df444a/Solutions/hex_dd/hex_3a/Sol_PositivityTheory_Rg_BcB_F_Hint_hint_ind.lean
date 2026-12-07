-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.Hint.hint_ind
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T17:29:28.255495+00:00
-- url     : https://prove2.me/submissions/b5ce62c1-4c57-4bbe-a189-7c74263a5f5b

import Definitions.hex_13.hex_96.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelRep
import Definitions.hex_75.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinsumOutOfLe
import Definitions.hex_fa.hex_d3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_AdelicHeckeBlocks_RStabApply
import Theorems.hex_6c.hex_da.Thm_PositivityTheory_Rg_BcB_F_Hint_mem_rStab
import Theorems.hex_6a.hex_21.Thm_PositivityTheory_Rg_BcB_F_Hint_ind_mul
import Theorems.hex_8c.hex_0c.Thm_PositivityTheory_Rg_BcB_F_Hint_out_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.BCT PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.G8
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf)
open PositivityTheory.Rg.BcN.F2 (mconv)
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F
attribute [local instance] borelG borelF borelH
open PositivityTheory.Rg.BcB.F.Hint
namespace PositivityTheory.Rg.BcB.F.Hint
theorem _root_.solution {H : Type} [Group H] (K : Subgroup H) : hint K ((K : Set H).indicator 1) = 1 := by
  have hle : K ≤ rStab ((K : Set H).indicator (1 : H → ℂ)) := fun k hk => mem_rStab (ind_mul K hk)
  rw [hint, inf_eq_right.2 hle, Subgroup.relIndex_self, Nat.cast_one, inv_one, one_mul,
    finsum_eq_single _ ((1 : H) : H ⧸ K)]
  · exact Set.indicator_of_mem (show _ ∈ (K : Set H) from (out_mem K _).2 rfl) _
  · intro q hq
    exact Set.indicator_of_notMem (show q.out ∉ (K : Set H) from fun h => hq ((out_mem K q).1 h)) _
end PositivityTheory.Rg.BcB.F.Hint
