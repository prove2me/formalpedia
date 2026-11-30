-- Prove2me | solution 1 for GlobalTheory.T.gramMap_fibreMeasure_localUnitary_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:04:17.577142+00:00
-- url     : https://prove2.me/submissions/a980bb11-060b-47e0-b55e-14a1682bab23

import Mathlib
import Definitions.hex_6d.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramMapFibreMeasureLocalUnitaryInvariant
import Definitions.hex_a8.hex_5c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_Measures
import Definitions.hex_92.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GramMapFibreMeasureLocalUnitaryInvariantStatement
import Theorems.hex_63.hex_d9.Thm_GlobalTheory_LocalFibreInvariant_fibre_invariant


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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (v : HeightOneSpectrum (𝓞 F)), ∀ a : ℕ, ∀ (μ : Measure (Fin a → Fin n → Fv F v ⊗[F] E)) (ν : Measure (HermR (Fv F v) σ a)), μ.IsAddHaarMeasure → ν.IsAddHaarMeasure → ∀ fib : HermR (Fv F v) σ a → Measure (Fin a → Fin n → Fv F v ⊗[F] E), IsFibreFamily μ (gramR (Fv F v) σ J) Subtype.val {X | LinearIndependent (Fv F v ⊗[F] E) X} ν Set.univ fib → ∀ (S : HermR (Fv F v) σ a) (g : HA (Fv F v) σ J), (fib S).map (fun X => g • X) = fib S := by
  first | exact @GlobalTheory.LocalFibreInvariant.fibre_invariant | exact GlobalTheory.LocalFibreInvariant.fibre_invariant | (intros; apply GlobalTheory.LocalFibreInvariant.fibre_invariant <;> assumption)
end _root_.GlobalTheory.T
