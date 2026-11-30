-- Prove2me | Theorems.hex_45.hex_35.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodness_KerBC_main
-- name    : GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC.main
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:38:10.710137+00:00
-- url     : https://prove2.me/theorems/4535408b-1cf4-59df-807f-fb5891868b91
-- title:
--   Ker BC: main
-- statement:
--   The Ker BC construction uses the main property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CharacterLatticeBaseChangeFree.lean#L229-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/CharacterLatticeBaseChangeFree.lean#L229-L285

import Mathlib
import Definitions.hex_4b.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LieLatticeData
import Definitions.hex_5a.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocFreeMapMkQIff
import Definitions.hex_6f.hex_30.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeGoodBaseChangeStatement
import Definitions.hex_ae.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeBaseChangeQuotientStatement
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SmulMemSpanOver
import Definitions.hex_0e.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_Imports
import Definitions.hex_5a.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_CharacterLatticeBaseChangeFree
import Theorems.hex_60.hex_a1.Thm_GlobalTheory_CompanionTheory_Ar_GraphRestrict_main
import Theorems.hex_67.hex_46.Thm_GlobalTheory_CompanionTheory_Ar_Num_LatticeGoodBaseChange_main
import Theorems.hex_f3.hex_6d.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeExt_main
import Theorems.hex_d6.hex_8b.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeKernel_main
import Theorems.hex_6a.hex_53.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeProj_main
import Theorems.hex_02.hex_82.Thm_GlobalTheory_CompanionTheory_Ar_Num_LocFreeSchanuel_main

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC
open GlobalTheory.CompanionTheory.Ar.Num

theorem GlobalTheory.CompanionTheory.Ar.Num.LatticeGoodness.KerBC.main : ∀ {o Ω : Type} [CommRing o] [Field Ω] [Algebra o Ω] {F : Type} [Zero F] [One F] [Fintype F] {n : ℕ} {Sg : Type} {r s : Sg → ℕ} (D : LieLatticeData Ω F n Sg r s) (R : Subalgebra o Ω) (p : ℕ) (w : Ω) (χ : Sg → F → Ω), CharData R p w χ → D.Base R p w → D.Good₁ R p χ → D.Good₂ R p χ → (∀ τ, mulLat w (stdLat R _) ≤ D.af R p (χ τ)) → ∀ (C : Type) [Field C] [Algebra o C] [Algebra Ω C] [IsScalarTower o Ω C] (RC : Subalgebra o C), (∀ a ∈ R, algebraMap Ω C a ∈ RC) → ∀ τ, (D.bc RC).kerH RC p τ (fun a => algebraMap Ω C (χ τ a)) = spanOver RC (bcMap Ω C _ '' D.kerH R p τ (χ τ)) := by sorry
