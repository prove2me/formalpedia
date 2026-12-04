-- Prove2me | Theorems.hex_38.hex_8e.Thm_GlobalTheory_CompanionTheory_KmIwahori_exists_factor
-- name    : GlobalTheory.CompanionTheory.KmIwahori.exists_factor
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:18:30.422152+00:00
-- url     : https://prove2.me/theorems/388ef7d6-fa53-5128-b76f-4461efa9c227
-- title:
--   Km Iwahori: exists factor
-- statement:
--   The Km Iwahori construction uses the exists factor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviEmbLeviProjMemKm.lean#L80-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LeviEmbLeviProjMemKm.lean#L80-L97

import Mathlib
import Definitions.hex_fd.hex_ca.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_LocalBaseChange_StrictDominanceCasselman_IsStrictlyDominant
import Definitions.hex_26.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorExists
import Definitions.hex_cf.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeOperatorJacquetEigenRight
import Definitions.hex_fa.hex_be.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ValuationDetOfMemKO
import Definitions.hex_36.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsJLeviMulJPlus
import Definitions.hex_0a.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeviEmbLeviProjMemKm
import Theorems.hex_c3.hex_77.Thm_Formalism_FrobeniusOrbits_Principal_one_ne
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d0.hex_63.Thm_GlobalTheory_CompanionTheory_HeckeJacquet_mem_Km_iff
import Theorems.hex_7a.hex_b7.Thm_GlobalTheory_CompanionTheory_HeckeJacquet_val_unif_lt_one
import Theorems.hex_cc.hex_fd.Thm_GlobalTheory_CompanionTheory_HeckeKm_mem_Km_iff
import Theorems.hex_1c.hex_68.Thm_GlobalTheory_JHMult_exists_factor
import Theorems.hex_06.hex_3d.Thm_GlobalTheory_LocGL_IwahoriFactor_one_ne
import Theorems.hex_15.hex_2d.Thm_GlobalTheory_LocGL_IwahoriFactor_one_same
import Theorems.hex_90.hex_91.Thm_GlobalTheory_RestrMeas_IsRestrGroup_exists_factor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL ValuativeRel PositivityTheory.Lbc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KmIwahori
open GlobalTheory.CompanionTheory.HeckeJacquet (mem_Km_iff val_unif_lt_one)
open GlobalTheory.LocGL.IwahoriFactor (one_same one_ne)
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {α : Type} {μ : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (μ a)]
  [∀ a, DecidableEq (μ a)]

theorem GlobalTheory.CompanionTheory.KmIwahori.exists_factor {N m : ℕ} (hm : 1 ≤ m) (e : (Σ a, μ a) ≃ Fin N) {x : GL (Fin N) k}
    (hx : x ∈ Zls.Km k N m) :
    ∃ a ∈ Zls.Km k N m ⊓ unipRadLower k e, ∃ b ∈ Zls.Km k N m ⊓ (leviEmb k e).range,
      ∃ c ∈ Zls.Km k N m ⊓ unipRad k e, x = a * b * c := by sorry
