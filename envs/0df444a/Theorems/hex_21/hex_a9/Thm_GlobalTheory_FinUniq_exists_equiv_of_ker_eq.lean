-- Prove2me | Theorems.hex_21.hex_a9.Thm_GlobalTheory_FinUniq_exists_equiv_of_ker_eq
-- name    : GlobalTheory.FinUniq.exists_equiv_of_ker_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T02:55:46.781119+00:00
-- url     : https://prove2.me/theorems/21a9f8a0-1bf6-5e04-891a-8de6f455037a
-- title:
--   Fin Uniq: exists equiv of ker eq
-- statement:
--   The Fin Uniq construction uses the exists equiv of ker eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedFiniteMapsRestriction.lean#L176-L182
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MatchedFiniteMapsRestriction.lean#L176-L182

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c3.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PairsOfSquareTriple
import Definitions.hex_82.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationCmExtensionStatement
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_83.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianSelfDualLatticeSpaceFormHermitianNondeg
import Definitions.hex_cd.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MatchedFiniteMapsRestriction
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_b2.hex_db.Thm_GlobalTheory_Core_Rk_MITower_ker
import Theorems.hex_9f.hex_8f.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_ker

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
noncomputable section
open GlobalTheory GlobalTheory.FinUniq

theorem GlobalTheory.FinUniq.exists_equiv_of_ker_eq {M P Q : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup P] [Module ℂ P]
    [AddCommGroup Q] [Module ℂ Q] (f : M →ₗ[ℂ] P) (g : M →ₗ[ℂ] Q) (hf : Function.Surjective f)
    (hg : Function.Surjective g) (h : LinearMap.ker f = LinearMap.ker g) : ∃ e : P ≃ₗ[ℂ] Q, ∀ x, g x = e (f x) := by sorry
