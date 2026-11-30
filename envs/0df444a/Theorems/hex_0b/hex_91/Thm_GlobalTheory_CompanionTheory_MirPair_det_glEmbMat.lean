-- Prove2me | Theorems.hex_0b.hex_91.Thm_GlobalTheory_CompanionTheory_MirPair_det_glEmbMat
-- name    : GlobalTheory.CompanionTheory.MirPair.det_glEmbMat
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:33:41.208616+00:00
-- url     : https://prove2.me/theorems/0b91804a-a917-5b80-82eb-452773eb110c
-- title:
--   Mir Pair: det gl Emb Mat
-- statement:
--   The Mir Pair construction uses the det gl Emb Mat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicCoefficientTranslation.lean#L19-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicCoefficientTranslation.lean#L19-L32

import Definitions.hex_a6.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ShearGL
import Definitions.hex_f0.hex_92.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicCoefficientTranslation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir GlobalTheory.SplitWeil GlobalTheory.CompanionTheory.MirFourier GlobalTheory.CompanionTheory.BZOnto.PerpSmall ValuativeRel Zc
open scoped Topology
open GlobalTheory.CompanionTheory.MirPair
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MirPair
variable {k : Type} [Field k]

theorem GlobalTheory.CompanionTheory.MirPair.det_glEmbMat (n : ℕ) (A : Matrix (Fin n) (Fin n) k) : (glEmbMat k n A).det = A.det := by sorry
