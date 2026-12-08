-- Prove2me | solution 1 for PositivityTheory.Rg.BcB.CG.PAut.autOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-08T17:08:21.785853+00:00
-- url     : https://prove2.me/submissions/64d773cc-a53a-4ef8-b689-1fc79a98d2e6

import Definitions.hex_9f.hex_e3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_CompatFub
import Definitions.hex_08.hex_34.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_InfinitesimalCharacterGL_BridgeSt
import Definitions.hex_65.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CenterActsByScalarOnEigenformsStatement
import Definitions.hex_d3.hex_c1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactConjugateRationalEntriesBounded
import Definitions.hex_71.hex_26.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_HeckeFubiniCompatibility_PFinInvMulInfGL
import Theorems.hex_4b.hex_74.Thm_PositivityTheory_Rg_BcB_CG_PAut_card_mOf
import Theorems.hex_8d.hex_b3.Thm_PositivityTheory_Rg_BcB_CG_PAut_hasInf_single
import Theorems.hex_0c.hex_1e.Thm_PositivityTheory_Rg_BcB_CG_PAut_hasInf_span
import Theorems.hex_c2.hex_9e.Thm_P2M_PositivityTheory_Rg_BcB_CG_PAut_slice__aut_9359cad8354c
import Theorems.hex_f5.hex_4c.Thm_P2M_PositivityTheory_Rg_BcB_CG_PAut_slice__aut_4c76fd8bae48

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.BcB.E PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.Rg.BcB.SpectralAccumulation (Hf finH TypeH)
open PositivityTheory.RgBcC.Bridge (along BridgeSt)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.CG PositivityTheory.Rg.BcB.CG.PAut
namespace PositivityTheory.Rg.BcB.CG.PAut
theorem _root_.solution (hB : BridgeSt) : AutOf := by
  intro E _ _ _ a b ι f K₁ K₂ W₁ W₂ χa χb C N hK₁ hK₂ hW₁ hW₂ hL hT hG hE
  refine ⟨?_, ?_, fun τ => ?_, fun τ => ?_⟩
  · rintro φ ⟨i, m₂, hφ⟩
    exact slice₁_aut hB hK₁ hW₁ hL hT hG hE φ i m₂ hφ
  · rintro φ ⟨i, m₁, hφ⟩
    exact slice₂_aut hB hK₂ hW₂ hL hT hG hE φ i m₁ hφ
  · refine hasInf_span _ τ _ (card_mOf χa τ) fun φ hφ => ?_
    obtain ⟨i, m₂, hφ⟩ := hφ
    exact hasInf_single hB χa φ (fun v g => by rw [hφ]; exact hE.1 i v g m₂) τ
  · refine hasInf_span _ τ _ (card_mOf χb τ) fun φ hφ => ?_
    obtain ⟨i, m₁, hφ⟩ := hφ
    exact hasInf_single hB χb φ (fun v g => by rw [hφ]; exact hE.2 i v g m₁) τ
end PositivityTheory.Rg.BcB.CG.PAut
