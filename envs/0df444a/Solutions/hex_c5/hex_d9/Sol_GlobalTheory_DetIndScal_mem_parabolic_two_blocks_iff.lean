-- Prove2me | solution 1 for GlobalTheory.DetIndScal.mem_parabolic_two_blocks_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:13:01.534482+00:00
-- url     : https://prove2.me/submissions/b7ece3f9-d9ec-4581-bba0-ecb41f86da71

import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_11.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullRankSB
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_0d.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatRankDeficientReductionStatement
import Definitions.hex_b8.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedScalarIrreducibleStatement
import Definitions.hex_65.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreMemInducedSpaceStatement
import Definitions.hex_d6.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenStabilizerSchwartzBruhatStatement
import Definitions.hex_33.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableFullRankFibreStatement
import Definitions.hex_b4.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FibreZeroMemCoinvariantsStatement
import Definitions.hex_00.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanCharacterTranslatesCoinvariant
import Definitions.hex_b3.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedCharIntertwiningUnif
import Theorems.hex_0e.hex_55.Thm_GlobalTheory_DetIndScal_blockIndex_zero
import Theorems.hex_27.hex_44.Thm_GlobalTheory_DetIndScal_blockIndex_one
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_06.hex_9a.Thm_GlobalTheory_SmGL_mem_parab_two
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThK.MidJac GlobalTheory.CuspBlock
noncomputable section
open GlobalTheory GlobalTheory.DetIndScal
open Matrix GlobalTheory.RankFibre
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.DetIndScal
theorem _root_.solution (a a' : ℕ) (p : GL (Fin (a + a')) k) :
    p ∈ parab k (e2 a a') ↔ p ∈ parab k (blocks a a') := by
  rw [mem_parab_iff, mem_parab_two]
  constructor
  · intro h j i
    have := h 1 0 j i (by decide)
    rwa [blockIndex_zero, blockIndex_one] at this
  · intro h c d i j hdc
    have hc : c = 1 := Fin.ext (by have := c.isLt; have : d.val < c.val := hdc; omega)
    have hd : d = 0 := Fin.ext (by have : d.val < c.val := hdc; have := c.isLt; omega)
    subst hc hd
    exact (congrArg₂ (fun x y => (p : Matrix (Fin (a + a')) (Fin (a + a')) k) x y) (blockIndex_one a a' i)
      (blockIndex_zero a a' j)).trans (h i j)
end GlobalTheory.DetIndScal
