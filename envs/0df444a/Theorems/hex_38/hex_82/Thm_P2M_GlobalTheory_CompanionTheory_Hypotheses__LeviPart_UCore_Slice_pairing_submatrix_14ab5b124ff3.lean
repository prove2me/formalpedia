-- Prove2me | Theorems.hex_38.hex_82.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_pairing_submatrix_14ab5b124ff3
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_pairing_submatrix_14ab5b124ff3
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T00:06:48.539221+00:00
-- url     : https://prove2.me/theorems/3882eed2-b7d3-5e35-afeb-09ff375a2837
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice pairing submatrix 14ab5b124ff3: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice pairing submatrix 14ab5b124f
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice pairing submatrix 14ab5b124ff3 construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Slice pairing submatrix 14ab5b124ff3 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsotropicFrameRankLeWittIndex.lean#L40-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/IsotropicFrameRankLeWittIndex.lean#L40-L54

import Mathlib
import Definitions.hex_bb.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CTFrameMatMulGram
import Definitions.hex_b1.hex_2f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ContinuousConjBlockEmbedding
import Definitions.hex_8d.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsotropicFrameRankLeWittIndex
import Theorems.hex_d8.hex_01.Thm_GlobalTheory_AutFunCompare_hT_col
import Theorems.hex_cc.hex_19.Thm_GlobalTheory_LocalQuad_HermClass_Congr_submatrix
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
import Theorems.hex_eb.hex_c2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UEmb_hT_col_4bd8d94ee6c5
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.Slice
open GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UEmb (hT_col)
open Formalism.UG (cT)
variable {D : D7} {V V' : HSp D} {ι : V'.V →ₗ[D.host.E] V.V}

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_pairing_submatrix_14ab5b124ff3 (hι : HSpace.IsIsomEmb V' V ι) {m m' : ℕ} {e : Fin m' → Fin m}
    {A B : Matrix (Fin V.rank) (Fin m) D.host.E} {A' B' : Matrix (Fin V'.rank) (Fin m') D.host.E}
    (hA : frameMat V V' ι * A' = A.submatrix id e) (hB : frameMat V V' ι * B' = B.submatrix id e) :
    cT (D.sp.cm.sig : D.host.E →+* D.host.E) A' * V'.gram * B' =
      (cT (D.sp.cm.sig : D.host.E →+* D.host.E) A * V.gram * B).submatrix e e := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«Slice».«pairing_submatrix» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_Slice_pairing_submatrix_14ab5b124ff3
