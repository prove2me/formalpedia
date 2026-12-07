-- Prove2me | Theorems.hex_0e.hex_38.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_CuspOfFrame_isCuspFun_of_isConstAlong_91d905b50e5d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_CuspOfFrame_isCuspFun_of_isConstAlong_91d905b50e5d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:30:09.866243+00:00
-- url     : https://prove2.me/theorems/0e38f225-9d38-5901-bbf3-36e144435771
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Cusp Of Frame is Cusp Fun of is Const Along 91d905b50e5d: P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Cusp Of Frame
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Cusp Of Frame is Cusp Fun of is Const Along 91d905b50e5d construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part UCore Cusp Of Frame is Cusp Fun of is Const Along 91d905b50e5d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RestrictedCuspConstantTermVanish.lean#L25-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/RestrictedCuspConstantTermVanish.lean#L25-L48

import Mathlib
import Definitions.hex_bb.hex_51.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_CTFrameMatMulGram
import Definitions.hex_6b.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LinearIndependentOfIsWittFrame
import Definitions.hex_6c.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_RestrictedCuspConstantTermVanish
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm
import Theorems.hex_be.hex_9c.Thm_GlobalTheory_Published_HeckeTateFunctionalEquation_cm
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.UCore.CuspOfFrame

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_CuspOfFrame_isCuspFun_of_isConstAlong_91d905b50e5d : ∀ (D : D7) (V : HSp D) (m : ℕ) (X Y : Matrix (Fin V.rank) (Fin m) D.host.E), GlobalTheory.SiegelSet.IsWittFrame D.sp.cm.sig V.gram X Y → (∀ (r : ℕ) (C : Matrix (Fin V.rank) (Fin r) D.host.E), IsIsoFrame V C → r ≤ m) → ∀ f : GA D V → ℂ, (∀ γ ∈ GQ V, ∀ g, f (γ * g) = f g) → (∀ k : Fin m, IsConstAlong D.sp.cm.sig V.gram X {k} f 0) → IsCuspFun V f := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«UCore».«CuspOfFrame».«isCuspFun_of_isConstAlong» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_UCore_CuspOfFrame_isCuspFun_of_isConstAlong_91d905b50e5d
