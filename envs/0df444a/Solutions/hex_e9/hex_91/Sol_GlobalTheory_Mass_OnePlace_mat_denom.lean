-- Prove2me | solution 1 for GlobalTheory.Mass.OnePlace.mat_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:40:59.361477+00:00
-- url     : https://prove2.me/submissions/b6aaef7c-7bd1-4f1e-84e5-0057dfc660d3

import Mathlib
import Definitions.hex_a4.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ClassMassEqSumOfBijective
import Definitions.hex_f1.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUnitaryClassRepTrivialAtCm
import Definitions.hex_b5.hex_a9.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_ClassSet
import Definitions.hex_8b.hex_79.Def_Formalism_HermitianLattices_HermitianLatticesProofs_LocBasic
import Definitions.hex_f1.hex_69.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_UnitaryTranspose
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_5c.hex_35.Thm_GlobalTheory_NormSum_RepAt_denom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.OnePlace
open NumberField IsDedekindDomain Formalism.UG Formalism.UG.P GlobalTheory.NormSum.RepAt
open scoped TensorProduct Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "𝔸" => FiniteAdeleRing (𝓞 F) F
local notation "𝒜" => E ⊗[F] FiniteAdeleRing (𝓞 F) F
local notation "𝒮" => tensInt (F := F) (FiniteAdeleRing (𝓞 F) F) (intOE E) (intAd F)
local notation "ιA" => inclE (F := F) (E := E) (FiniteAdeleRing (𝓞 F) F)
namespace GlobalTheory.Mass.OnePlace
theorem _root_.solution {n : ℕ} (M : Matrix (Fin n) (Fin n) 𝒜) : ∃ d : ℕ, 0 < d ∧ d • M ∈ matIn 𝒮 n := by
  choose m hm0 hm using fun ij : Fin n × Fin n => denom (M ij.1 ij.2)
  refine ⟨∏ ij, m ij, Finset.prod_pos fun ij _ => hm0 ij, fun i j => ?_⟩
  rw [Matrix.smul_apply, nsmul_eq_mul, ← Finset.prod_erase_mul _ _ (Finset.mem_univ (i, j)), Nat.cast_mul,
    mul_assoc]
  exact mul_mem (natCast_mem _ _) (hm (i, j))
end GlobalTheory.Mass.OnePlace
