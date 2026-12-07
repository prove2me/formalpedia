-- Prove2me | Theorems.hex_03.hex_aa.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_Proj_prM_unip_frameMat_540ea901e737
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_Proj_prM_unip_frameMat_540ea901e737
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:28:00.922578+00:00
-- url     : https://prove2.me/theorems/03aa036c-4c09-50c1-b27c-351813e5598c
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Proj pr M unip frame Mat 540ea901e737: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Proj pr M unip frame
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Proj pr M unip frame Mat 540ea901e737 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice Proj pr M unip frame Mat 540ea901e737 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HermitianFormChangeOfBasisLie.lean#L58-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HermitianFormChangeOfBasisLie.lean#L58-L72

import Mathlib
import Definitions.hex_bb.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CTFrameMatMulGram
import Definitions.hex_80.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianFormChangeOfBasisLie
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice.Proj
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice
open scoped GlobalTheory.MixModel
variable {D : D7} {V V' : HSp D} {ι : V'.V →ₗ[D.host.E] V.V} {m : ℕ}
  {X : Matrix (Fin V.rank) (Fin m) D.host.E} {T : Finset (Fin m)}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_Proj_prM_unip_frameMat_540ea901e737 (hι : HSpace.IsIsomEmb V' V ι)
    (h : ∀ i ∈ upTo T, ∀ v' : V'.V, V.hT (V.frame.equivFun.symm fun j => X j i) (ι v') = 0)
    {a : GA D V} (ha : a ∈ unip D.sp.cm.sig V.gram X T) :
    adMat D.host.F (prM V V' ι) ⬝ (matHom V a).1 ⬝ adMat D.host.F (frameMat V V' ι) = 1 := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«Slice».«Proj».«prM_unip_frameMat» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_Proj_prM_unip_frameMat_540ea901e737
