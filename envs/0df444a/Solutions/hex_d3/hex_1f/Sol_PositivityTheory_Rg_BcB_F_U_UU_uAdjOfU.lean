-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.F.U.UU.uAdjOfU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T20:22:04.61692+00:00
-- url     : https://prove2.me/submissions/d0646dca-ed7c-471f-9d19-1ca19f01c4a4

import Definitions.hex_3a.hex_be.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_ExistsEigv
import Definitions.hex_2a.hex_e6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SphStarU
import Definitions.hex_96.hex_60.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_SphericalHeckeUnitary_PuSphHecke
import Theorems.hex_42.hex_97.Thm_PositivityTheory_Rg_BcB_F_U_UU_pu_lev
import Theorems.hex_3a.hex_23.Thm_Formalism_DivisionValues_W5_blk
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_1c.hex_4f.Thm_PositivityTheory_Rg_BcB_F_U_sph_line


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC GlobalTheory.BCT
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.F PositivityTheory.Rg.BcB.F.U PositivityTheory.Rg.BcB.F.U.UU
open PositivityTheory.Rg.BcB.F.Eig
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace PositivityTheory.Rg.BcB.F.U.UU
theorem _root_.solution : DiagAlg → LocAlg → SphOne → CompUnit → SphStarU → UAdj := by
  intro hD hL h1 hC hS E _ _ _ hE n S lam K' F B g R hB x hx
  rcases x with c | ⟨w0, h⟩
  · refine ⟨trivial, ?_⟩
    unfold UMod.op
    rw [(hD _ _ R.blk _ 0 0).2.2.2]
    rfl
  · obtain ⟨hw, hwB, hh⟩ := hx
    have hlev := pu_lev hB w0 hwB
    refine ⟨⟨hw, hwB, (hL E n w0 (SmIrr.triv _) (KL n w0) hlev h h hh hh).2.2.2.1⟩, ?_⟩
    unfold UMod.op
    rw [(hD _ _ R.blk _ 0 0).2.2.2]
    congr 1
    funext i
    exact (hS E hE n w0 (F.σ i w0) (hC E n (F.π i) (F.comp i).1 w0 _ ((F.comp i).2.2.2 w0 hw).1)
      (sph_line h1 hE F hB i w0 hw hwB) h h hh hh).2.1
end PositivityTheory.Rg.BcB.F.U.UU
