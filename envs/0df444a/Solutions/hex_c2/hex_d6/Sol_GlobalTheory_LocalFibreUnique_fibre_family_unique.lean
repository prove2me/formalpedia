-- Prove2me | solution 1 for GlobalTheory.LocalFibreUnique.fibre_family_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:44:26.831511+00:00
-- url     : https://prove2.me/submissions/155e22fd-53d9-4129-b685-f60bfe4a0d1b

import Mathlib
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_93.hex_b0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_FibUniq
import Definitions.hex_ed.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_DensFibV
import Definitions.hex_d2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FibreFamilyUnique
import Theorems.hex_a3.hex_c7.Thm_PI_VolStabS_FibUniq_fib_eq_tens
import Theorems.hex_7c.hex_80.Thm_PI_VolStabS_TensAllW_lip_field
import Theorems.hex_37.hex_50.Thm_PI_VolStabS_isOpen_units_Fv
import Theorems.hex_bb.hex_2e.Thm_PI_VolStabS_locallyCompact_Fv
import Theorems.hex_e2.hex_45.Thm_PI_VolStabS_secondCountable_Fv
import Theorems.hex_1e.hex_81.Thm_PI_VolStabS_sigma_invol


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.Measures
open scoped TensorProduct ENNReal
open GlobalTheory GlobalTheory.LocalFibreUnique
namespace GlobalTheory.LocalFibreUnique
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (v : HeightOneSpectrum (𝓞 F)), ∀ a : ℕ, ∀ (μ : Measure (Fin a → Fin n → Fv F v ⊗[F] E)) (ν : Measure (HermR (Fv F v) σ a)), μ.IsAddHaarMeasure → ν.IsAddHaarMeasure → ∀ fib : HermR (Fv F v) σ a → Measure (Fin a → Fin n → Fv F v ⊗[F] E), IsFibreFamily μ (gramR (Fv F v) σ J) Subtype.val {X | LinearIndependent (Fv F v ⊗[F] E) X} ν Set.univ fib → ∀ fib' : HermR (Fv F v) σ a → Measure (Fin a → Fin n → Fv F v ⊗[F] E), IsFibreFamily μ (gramR (Fv F v) σ J) Subtype.val {X | LinearIndependent (Fv F v ⊗[F] E) X} ν Set.univ fib' → fib = fib' := by
  intro F E _ _ _ _ _ σ hE n J hJ v a μ ν hμ hν fib h1 fib' h2
  have : FiniteDimensional F E := Module.finite_of_finrank_pos (by rw [hE.2.2.1]; norm_num)
  have hσ : ∀ x, σ (σ x) = x := PI.VolStabS.sigma_invol σ hE.2.2.2
  have := PI.VolStabS.secondCountable_Fv F v
  have := PI.VolStabS.locallyCompact_Fv F v
  exact PI.VolStabS.FibUniq.fib_eq_tens σ hσ J hJ.1 a (Fv F v) (PI.VolStabS.isOpen_units_Fv F v)
    (PI.VolStabS.TensAllW.lip_field _) μ ν fib fib' h1 h2
end GlobalTheory.LocalFibreUnique
