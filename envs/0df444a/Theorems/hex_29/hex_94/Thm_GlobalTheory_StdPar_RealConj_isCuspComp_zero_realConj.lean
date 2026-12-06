-- Prove2me | Theorems.hex_29.hex_94.Thm_GlobalTheory_StdPar_RealConj_isCuspComp_zero_realConj
-- name    : GlobalTheory.StdPar.RealConj.isCuspComp_zero_realConj
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:22:05.620244+00:00
-- url     : https://prove2.me/theorems/29942837-a458-5461-9b09-b164881f79b8
-- title:
--   Real Conj: is Cusp Comp zero real Conj
-- statement:
--   The Real Conj construction uses the is Cusp Comp zero real Conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicConjMaxCompact.lean#L94-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AutomorphicConjMaxCompact.lean#L94-L106

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_b5.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InducedSectionZFinite
import Definitions.hex_47.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AutomorphicConjMaxCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.DescB GlobalTheory.ThK.FlagCT GlobalTheory.ThK.FlagPar
noncomputable section
open GlobalTheory GlobalTheory.StdPar GlobalTheory.StdPar.RealConj
open GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.StdPar
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E} {S : Finset (Fin r)}
variable {K₁ K₂ : Subgroup (GAd σ J)} {a : GAd σ J}

theorem GlobalTheory.StdPar.RealConj.isCuspComp_zero_realConj : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E),
      GlobalTheory.SiegelSet.IsWittFrame σ J X Y → ∀ (K₁ K₂ : Subgroup (GAd σ J)) (a : GAd σ J), a ∈ GlobalTheory.AdelicU.infPts σ J →
        (∀ k, k ∈ K₂ ↔ a * k * a⁻¹ ∈ K₁) → ∀ (S : Finset (Fin r)) (φ : GAd σ J → ℂ),
          GlobalTheory.StdPar.IsCuspComp σ J X Y S K₁ φ 0 → GlobalTheory.StdPar.IsCuspComp σ J X Y S K₂ φ 0 := by sorry
