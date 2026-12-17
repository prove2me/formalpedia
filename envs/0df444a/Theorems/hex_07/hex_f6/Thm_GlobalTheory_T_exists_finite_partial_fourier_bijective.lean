-- Prove2me | Theorems.hex_07.hex_f6.Thm_GlobalTheory_T_exists_finite_partial_fourier_bijective
-- name    : GlobalTheory.T.exists_finite_partial_fourier_bijective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:09:40.490147+00:00
-- url     : https://prove2.me/theorems/07f6f6c1-d431-5f99-8d51-59db4acfd90c
-- title:
--   T: exists finite partial fourier bijective
-- statement:
--   The T construction uses the exists finite partial fourier bijective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinitePartialFourierBijectiveStatement.lean#L25-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFinitePartialFourierBijectiveStatement.lean#L25-L36

import Mathlib
import Definitions.hex_90.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePartialFourierBijective
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_5b.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsDblOf
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_53.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicWeilRepSchrodingerModelUnique
import Definitions.hex_42.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductFunctionOnSumCoordsMemAdelicSchwartzSpace
import Definitions.hex_ec.hex_20.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestriction
import Definitions.hex_93.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StarMemAdelicSchwartzSpaceNumberField
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_4c.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinitePartialFourierBijectiveStatement
import Theorems.hex_41.hex_fa.Thm_GlobalTheory_AdelicUnitaryTop_locallyCompact_finiteAdele
import Theorems.hex_f6.hex_d1.Thm_GlobalTheory_AdelicUnitaryTop_secondCountable_finiteAdele
import Theorems.hex_82.hex_a9.Thm_GlobalTheory_AdelicUnitaryTop_t2Space_finiteAdeleRing_of_numberField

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.MixXChar GlobalTheory.DblEval
open GlobalTheory.Doubling (absE)
open scoped Classical
attribute [local instance] GlobalTheory.AdelicUnitaryTop.locallyCompact_finiteAdele
  GlobalTheory.AdelicUnitaryTop.secondCountable_finiteAdele GlobalTheory.AdelicUnitaryTop.t2Space_finiteAdeleRing_of_numberField
  GlobalTheory.DiagForm.measAf GlobalTheory.DiagForm.borelAf
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_finite_partial_fourier_bijective : ∀ (F : Type) [Field F] [NumberField F] (ψ : AddChar (AF F) ℂ), IsStd ψ → ∀ (κ : Type) [Fintype κ],
    ∃ B : ((κ ⊕ κ → FiniteAdeleRing (𝓞 F) F) → ℂ) →ₗ[ℂ] ((κ ⊕ κ → FiniteAdeleRing (𝓞 F) F) → ℂ),
      (∀ g ∈ SB (κ ⊕ κ → FiniteAdeleRing (𝓞 F) F), B g ∈ SB (κ ⊕ κ → FiniteAdeleRing (𝓞 F) F)) ∧
      (∀ g ∈ SB (κ ⊕ κ → FiniteAdeleRing (𝓞 F) F), ∃ g' ∈ SB (κ ⊕ κ → FiniteAdeleRing (𝓞 F) F), B g' = g) ∧
      (∀ z : κ ⊕ κ → FiniteAdeleRing (𝓞 F) F, ∃ x y : κ → FiniteAdeleRing (𝓞 F) F,
        ∀ g ∈ SB (κ ⊕ κ → FiniteAdeleRing (𝓞 F) F),
          B (fun u => ψ (((0, u ⬝ᵥ z) : InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) : AF F) * g u) =
            fun u => ψ (((0, u ⬝ᵥ Sum.elim y (-y)) : InfiniteAdeleRing F × FiniteAdeleRing (𝓞 F) F) : AF F) *
              B g (u + Sum.elim x x)) ∧
      ∃ C : ℂ, C ≠ 0 ∧ ∀ g ∈ SB (κ ⊕ κ → FiniteAdeleRing (𝓞 F) F),
        ∫ v : κ → FiniteAdeleRing (𝓞 F) F, B g (Sum.elim v v) ∂Measure.addHaar = C * g 0 := by sorry
