-- Prove2me | solution 1 for GlobalTheory.T.cusp_form_constant_term_vanishes_alt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:58:37.626482+00:00
-- url     : https://prove2.me/submissions/40369411-6878-4243-81a3-404e01176254

import Mathlib
import Definitions.hex_8f.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspOnTranslCompact
import Mathlib
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_fe.hex_8f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsConstAlongSingleton_e9345436ce1f836b
import Definitions.hex_25.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CuspFormConstantTermVanishesAltBis
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_b4.hex_c5.Thm_GlobalTheory_StdPar_isCuspOn_transl_compact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ComplexConjugate
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J →
      ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin r) E), GlobalTheory.SiegelSet.IsWittFrame σ J X Y → ∀ (S : Finset (Fin r)) (K : Subgroup (GAd σ J)), K ≤ infPts σ J →
      ∀ ψ : GAd σ J → ℂ, GlobalTheory.StdPar.IsCuspOn σ J X Y S K ψ → ∀ C : Subgroup (GAd σ J), IsCompact (C : Set (GAd σ J)) →
        (∀ y ∈ C, ofInf σ J (projInf σ J y) ∈ K) →
        (∀ y ∈ C, GlobalTheory.StdPar.IsCuspOn σ J X Y S K (fun g => ψ (g * y))) ∧
          FiniteDimensional ℂ (Submodule.span ℂ {f : GAd σ J → ℂ | ∃ y ∈ C, f = fun g => ψ (g * y)}) := by
  first | exact @GlobalTheory.StdPar.isCuspOn_transl_compact | exact GlobalTheory.StdPar.isCuspOn_transl_compact | (intros; apply GlobalTheory.StdPar.isCuspOn_transl_compact <;> assumption)
end _root_.GlobalTheory.T
