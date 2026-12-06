-- Prove2me | Theorems.hex_47.hex_ae.Thm_GlobalTheory_CompanionTheory_SiegelFrameDet_corner_conj
-- name    : GlobalTheory.CompanionTheory.SiegelFrameDet.corner_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T18:54:38.870789+00:00
-- url     : https://prove2.me/theorems/47ae5135-b945-5dde-9aa6-b26858e70160
-- title:
--   Siegel Frame Det: corner conj
-- statement:
--   The Siegel Frame Det construction uses the corner conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockDetParabolicFrame.lean#L20-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BlockDetParabolicFrame.lean#L20-L37

import Mathlib
import Definitions.hex_b0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFrameEquivSymm
import Definitions.hex_42.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockDeterminantLaw
import Definitions.hex_5a.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviDecompOfBlockDet
import Definitions.hex_2f.hex_32.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BlockDetParabolicFrame
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.RgEis GlobalTheory.CompanionTheory.SiegelFrame
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelFrameDet

theorem GlobalTheory.CompanionTheory.SiegelFrameDet.corner_conj {R : Type} [CommRing R] {β : Type} [Fintype β] [DecidableEq β]
    (B P Bi : Matrix (β ⊕ β) (β ⊕ β) R) (T Ti s : Matrix β β R) (C D : Matrix (β ⊕ β) β R)
    (hC : C = Matrix.fromRows (1 : Matrix β β R) 0)
    (hBi : Bi * B = 1) (hTi : T * Ti = 1)
    (hB : (B * C : Matrix (β ⊕ β) β R) = (D * T : Matrix (β ⊕ β) β R))
    (hP : (P * D : Matrix (β ⊕ β) β R) = (D * s : Matrix (β ⊕ β) β R)) (r c : β) :
    (Bi * P * B) (Sum.inl r) (Sum.inl c) = (Ti * s * T) r c := by sorry
