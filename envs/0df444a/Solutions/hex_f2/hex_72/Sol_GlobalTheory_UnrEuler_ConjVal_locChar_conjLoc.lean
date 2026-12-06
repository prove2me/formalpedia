-- Prove2me | solution 1 for GlobalTheory.UnrEuler.ConjVal.locChar_conjLoc
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T03:35:47.952478+00:00
-- url     : https://prove2.me/submissions/5205169f-1db7-42be-8f0a-9e8ef8ddf2c6

import Mathlib
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_9c.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DefiniteUnitaryClassSetFinite
import Definitions.hex_d1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuadraticPowerCharacterSplitPlacesValuesInverse
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_96.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjugateCurvePointAdditionCompat
import Theorems.hex_cd.hex_08.Thm_GlobalTheory_Doubling_algebraMap_norm_eq
import Theorems.hex_8d.hex_f7.Thm_GlobalTheory_UnrEuler_ConjVal_sigR_locIdele
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnrEuler GlobalTheory.UnrEuler.ConjVal
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UnrEuler Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped nonZeroDivisors TensorProduct
open Formalism.L2.Host (aboveF)
open GlobalTheory.CuspRep (conjSrc conjLoc conjFin conjLoc_spec conjPl_conjSrc conjSrc_injective)
open GlobalTheory.Mem.Chr (ConjPl)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
theorem solution {σ : E →ₐ[F] E} (hE : IsCMExt F E σ) {c : E ≃+* E} (hc : ∀ x, σ x = c x) {ν : Chr F E}
    (hν : ∀ x : (AF F)ˣ, ν (Units.map (algebraMap (AF F) (AE F E) : AF F →* AE F E) x) = 1)
    (w : HeightOneSpectrum (𝓞 E)) (x : ((conjSrc c w).adicCompletion E)ˣ) :
    locChar ν w (Units.map (conjLoc c w).toMonoidHom x) = (locChar ν (conjSrc c w) x)⁻¹ := by
  have e : Units.map (algebraMap (AF F) (AE F E) : AF F →* AE F E)
      (Units.map (Algebra.norm (AF F) : AF F ⊗[F] E →* AF F) (locIdele F (conjSrc c w) x)) =
      locIdele F (conjSrc c w) x * locIdele F w (Units.map (conjLoc c w).toMonoidHom x) :=
    Units.ext (by
      rw [Units.val_mul, ← sigR_locIdele hc]
      exact GlobalTheory.Doubling.algebraMap_norm_eq hE _)
  have k := hν (Units.map (Algebra.norm (AF F) : AF F ⊗[F] E →* AF F) (locIdele F (conjSrc c w) x))
  rw [e, map_mul] at k
  refine eq_inv_of_mul_eq_one_right ?_
  exact (map_mul Circle.toUnits _ _).symm.trans ((congrArg Circle.toUnits k).trans (map_one _))
