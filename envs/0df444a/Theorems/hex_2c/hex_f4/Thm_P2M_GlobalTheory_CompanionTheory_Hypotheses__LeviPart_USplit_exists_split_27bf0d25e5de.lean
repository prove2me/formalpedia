-- Prove2me | Theorems.hex_2c.hex_f4.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_exists_split_27bf0d25e5de
-- name    : P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_exists_split_27bf0d25e5de
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T21:24:49.510936+00:00
-- url     : https://prove2.me/theorems/2cf44ea3-f0c0-5740-b2b7-6e9e0ede705b
-- title:
--   P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit exists split 27bf0d25e5de: P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit exists split 27bf0d25e5de
-- statement:
--   The P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit exists split 27bf0d25e5de construction uses the P2 M Global Theory Companion Theory Hypotheses  Levi Part USplit exists split 27bf0d25e5de property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HermitianPartLeLevi.lean#L324-L330
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GlobalProofs/HermitianPartLeLevi.lean#L324-L330

import Mathlib
import Definitions.hex_68.hex_9b.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsAdaptedEmpty
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Definitions.hex_89.hex_19.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_ExistsUnitOfComm
import Definitions.hex_38.hex_db.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_HermitianPartLeLevi
import Theorems.hex_76.hex_59.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_exists_split
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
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
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.USplit
open GlobalTheory.CompanionTheory.LeviGen (prj prX prY onPart ind)
open Formalism.UG (cT)

theorem P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_exists_split_27bf0d25e5de : ∀ (D : D7) (V : HSp D) (m : ℕ) (X Y : Matrix (Fin V.rank) (Fin m) D.host.E),
    GlobalTheory.SiegelSet.IsWittFrame D.sp.cm.sig V.gram X Y → ∀ (T : Finset (Fin m)), ∀ mm ∈ levi D.sp.cm.sig V.gram X Y T,
    ∃ mH ∈ uPart D.sp.cm.sig V.gram X Y T, ∃ mo ∈ levi D.sp.cm.sig V.gram X Y T,
      (∀ t ∈ uPart D.sp.cm.sig V.gram X Y T, t * mo = mo * t) ∧ mm = mH * mo := by sorry

alias «GlobalTheory».«CompanionTheory».«Hypotheses₂».«LeviPart».«USplit».«exists_split» := P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_USplit_exists_split_27bf0d25e5de
