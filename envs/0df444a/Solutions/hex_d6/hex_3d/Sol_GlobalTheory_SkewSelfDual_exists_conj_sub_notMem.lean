-- Prove2me | solution 1 for GlobalTheory.SkewSelfDual.exists_conj_sub_notMem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T05:00:30.61301+00:00
-- url     : https://prove2.me/submissions/5ad896cb-f455-4cd1-a588-fdb5112d51bb

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_25.hex_b8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_AdelicIsomorphismStatement
import Definitions.hex_45.hex_c4.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonemptyParameterModels_UnitaryPointsRankZeroSubsingleton
import Definitions.hex_e6.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BridgeSIsBridge
import Definitions.hex_e5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SpanEqTopOfSmul
import Definitions.hex_0b.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SkewHermitianFormIntegralLatticeExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2a.hex_a7.Thm_Formalism_IndefR_FWT_KapIs_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
open Matrix
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.SkewSelfDual
open GlobalTheory.ModularLattice
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E]
namespace GlobalTheory.SkewSelfDual
theorem _root_.solution {F : Type} [Field F] [NumberField F] [Algebra F E] (σ : E →ₐ[F] E)
    (hun : Algebra.Unramified (𝓞 F) (𝓞 E)) {c : E} (hc : σ c ≠ c) (p : Ideal (𝓞 E)) (hp : p.IsMaximal) :
    ∃ θ, conjO (σ : E →+* E) θ - θ ∉ p := by
  by_contra hcon
  push Not at hcon
  have h1 : RingOfIntegers.mapAlgHom σ = AlgHom.id (𝓞 F) (𝓞 E) :=
    Algebra.FormallyUnramified.ext_of_iInf p (Ideal.iInf_pow_eq_bot_of_isDomain p hp.ne_top)
      fun x => Ideal.Quotient.eq.2 (hcon x)
  have h2 : ∀ o : 𝓞 E, σ (algebraMap (𝓞 E) E o) = algebraMap (𝓞 E) E o := fun o =>
    congrArg (algebraMap (𝓞 E) E) (AlgHom.congr_fun h1 o)
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 E) c
  exact hc (by rw [map_div₀, h2, h2])
end GlobalTheory.SkewSelfDual
