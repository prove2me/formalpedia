-- Prove2me | solution 1 for Formalism.L2.SG.NGAnalytic.stepLocGenPinnedC_of_loc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:01:50.705144+00:00
-- url     : https://prove2.me/submissions/a90656d9-dfeb-41cc-9e6f-801e01b0e6f9

import Mathlib
import Definitions.hex_e1.hex_93.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StepHeightOfNormOne
import Definitions.hex_4b.hex_d0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_MassDataConc
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Theorems.hex_a5.hex_ed.Thm_Formalism_L2_SG_NGAnalytic_localInput_of_le
import Theorems.hex_06.hex_0d.Thm_Formalism_L2_SG_NGAnalytic_nPt_nonneg
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE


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
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting
  Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.FourierDecayAlt Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.NGCut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.NGAnalytic
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.L2.SG.NGAnalytic
theorem _root_.solution (h : StepLocPinnedC) : StepLocGenPinnedC := by
  intro Cg cb Cw cT CT C0
  obtain ⟨C1, C0n, CSt, hCSt, C'₀, Cl₀, h1⟩ := h Cg cb Cw cT CT C0
  refine ⟨C1, C0n, CSt, hCSt, C'₀, Cl₀, fun C' Cl hC hL D large₂ X Y u u' hctx hb X0 ψ htie sd C Th F0 what₂ vR Q i0 i0'
    νq Irat Ire hok ν hν => ?_⟩
  obtain ⟨s, hs1, hs0, hs2, hle⟩ :=
    h1 C' Cl hC hL D large₂ X Y u u' hctx hb X0 ψ htie sd C Th F0 what₂ vR Q i0 i0' νq Irat Ire hok ν hν
  have hrd : 0 < D.host.rdE := by
    unfold Formalism.BasicNotions.Host.rdE
    exact Real.rpow_pos_of_pos (abs_pos.mpr (by exact_mod_cast NumberField.discr_ne_zero _)) _
  let AAre := PN.abelian₂ (2 * D.host.v) D.R.rS D.R.k D.R.f * (bkU X hb Y u u' X0 ψ sd C Th vR Q i0 i0' νq).AA
  let N0 := NOf2 Y u u' (sc s ν) ν (fun _ => 0)
  let ng : PN.Pts D.host.E D.R.rS → ℝ := fun γ => AAre * 2 * N0.Hh γ ^ PN.eN D.R.rS * N0.n γ
  refine ⟨s, ng, 2, hs1, hs0, hs2, by norm_num, le_refl _,
    localInput_of_le (Y.tO u u') (NOf2 Y u u' (sc s ν) ν ng) C1 C0n D.R.k AAre hle (fun γ => rfl),
    fun γ _ => ⟨?_, le_refl _⟩⟩
  exact nPt_nonneg D.host.rdE hrd _ _ _
end Formalism.L2.SG.NGAnalytic
