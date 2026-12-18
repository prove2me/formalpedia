-- Prove2me | Theorems.hex_01.hex_f7.Thm_GlobalTheory_ChainParts_PartExact_exists_retract
-- name    : GlobalTheory.ChainParts.PartExact.exists_retract
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-17T21:58:03.6543+00:00
-- url     : https://prove2.me/theorems/01f7ef26-9eda-54a2-8c29-5f5800f14279
-- title:
--   Part Exact: exists retract
-- statement:
--   The Part Exact construction uses the exists retract property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentProjectionFunctorLinearExact.lean#L68-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdempotentProjectionFunctorLinearExact.lean#L68-L74

import Mathlib
import Definitions.hex_a9.hex_44.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsBaseEqChain
import Definitions.hex_91.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FaithfulSMulAlgClosure
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_11.hex_17.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PrismaticDieudonnePerfd_e5b6444a9195bfaf
import Definitions.hex_1c.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIsoRestrictPushforwardUnit
import Definitions.hex_44.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EAComm
import Definitions.hex_55.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentProjectionFunctorLinearExact
import Theorems.hex_30.hex_86.Thm_Formalism_DivisionValues_FinitelyNonzeroLinear_exists_retract
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5d.hex_9c.Thm_GlobalTheory_Ex_ThetaDescent_exists_retract
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_fb.hex_97.Thm_GlobalTheory_HilbertFamily_exists_retract
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.ChainParts
noncomputable section
open GlobalTheory GlobalTheory.ChainParts GlobalTheory.ChainParts.PartExact
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O} {Λ : Type} [CommRing Λ]
  {n : ℕ} (c : Fin n → Γ(B.X, ⊤)) (a : Fin n → Λ)

theorem GlobalTheory.ChainParts.PartExact.exists_retract (S : ShortComplex (AM B Λ)) (h₁ : eA S.X₁ c a ≫ eA S.X₁ c a = eA S.X₁ c a)
    (h₂ : eA S.X₂ c a ≫ eA S.X₂ c a = eA S.X₂ c a) (h₃ : eA S.X₃ c a ≫ eA S.X₃ c a = eA S.X₃ c a) :
    ∃ (φ : S.map (partF c a) ⟶ S.map (Action.forget B.X.Modules Λ))
      (ψ : S.map (Action.forget B.X.Modules Λ) ⟶ S.map (partF c a)), φ ≫ ψ = 𝟙 _ := by sorry
