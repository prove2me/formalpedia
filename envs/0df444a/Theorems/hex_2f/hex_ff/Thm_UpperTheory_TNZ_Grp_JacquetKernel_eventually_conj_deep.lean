-- Prove2me | Theorems.hex_2f.hex_ff.Thm_UpperTheory_TNZ_Grp_JacquetKernel_eventually_conj_deep
-- name    : UpperTheory.TNZ.Grp.JacquetKernel.eventually_conj_deep
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T11:32:01.695757+00:00
-- url     : https://prove2.me/theorems/2fffd513-fc4b-5303-968a-26364a73bc36
-- title:
--   Jacquet Kernel: eventually conj deep
-- statement:
--   The Jacquet Kernel construction uses the eventually conj deep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/JacquetKernel.lean#L65-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/JacquetKernel.lean#L65-L97

import Definitions.hex_99.hex_66.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_NonzeroLeviEigenvectorExists
import Definitions.hex_de.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ApplyMemTwKerOfNormalizer
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_94.hex_4d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_JacquetKernel
import Theorems.hex_b0.hex_9b.Thm_Formalism_L2_Col_Deco_SameOff_dia
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_88.hex_25.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_FormulaFAux_hc1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.Grp UpperTheory.TNZ.Grp.JacquetKernel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ} (G : Grp k n)

theorem UpperTheory.TNZ.Grp.JacquetKernel.eventually_conj_deep {c : k} (hc : c ≠ 0) (hc1 : GlobalTheory.IwahoriInj.Deep 1 c) {u : GL (Fin n) k}
    (hu : u ∈ unipRad k G.e) :
    ∀ᶠ m : ℕ in Filter.atTop, ∀ i j, GlobalTheory.IwahoriInj.Deep 0
      (((GlobalTheory.DepthZeroJac.dia G.e hc (fun a => m * (G.s - 1 - (a : ℕ))) * u *
        (GlobalTheory.DepthZeroJac.dia G.e hc (fun a => m * (G.s - 1 - (a : ℕ))))⁻¹).val - 1) i j) := by sorry
