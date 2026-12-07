-- Prove2me | Theorems.hex_15.hex_b3.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_part_commute_3c61490b7b1d
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_part_commute_3c61490b7b1d
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T16:21:00.135274+00:00
-- url     : https://prove2.me/theorems/15b3a2b1-9489-50a5-8a85-a9710c97800c
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm part commute 3c61490b7b1d: P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm part commute 3c61490b7b1d
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm part commute 3c61490b7b1d construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part Comm part commute 3c61490b7b1d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L258-L269
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/LeviEqISupParts.lean#L258-L269

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_part_commute_3c61490b7b1d : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), GlobalTheory.SiegelSet.IsWittFrame σ J X Y → ∀ T : Finset (Fin r), Pairwise fun i j : Option {k // k ∈ T} => ∀ x y : GAd σ J, x ∈ part σ J X Y T i → y ∈ part σ J X Y T j → Commute x y := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«Comm».«part_commute» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_part_commute_3c61490b7b1d
