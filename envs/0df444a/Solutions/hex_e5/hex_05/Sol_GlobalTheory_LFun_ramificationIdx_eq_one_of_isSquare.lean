-- Prove2me | solution 1 for GlobalTheory.LFun.ramificationIdx_eq_one_of_isSquare
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:16:48.812481+00:00
-- url     : https://prove2.me/submissions/ca594aec-4fcf-412e-88e8-70dbe55d23d7

import Mathlib
import Definitions.hex_30.hex_4a.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksDefs
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_59.hex_27.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAdeleRingTensorEquivInfiniteProdFinite
import Definitions.hex_e4.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousSymmFinite
import Definitions.hex_e1.hex_de.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsLocalNonnormOfNonsquareAdicCompletion
import Definitions.hex_b8.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFinitePlaceIdempotentBaseChangeAdeles
import Definitions.hex_da.hex_84.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProdInfMulFinPart
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_33.hex_19.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemNormGroupIffEverywhereNorm
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Theorems.hex_a9.hex_e0.Thm_GlobalTheory_LFun_valued_alg
import Theorems.hex_cb.hex_9e.Thm_GlobalTheory_LFun_valued_complMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a7.hex_97.Thm_Formalism_L2_Host_unif_spec
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_93.hex_35.Thm_GlobalTheory_QuadSymbol_mem_normGroup_iff_form


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LFun
open scoped TensorProduct
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.UG (IsInertAt)
open Formalism.MainNotions.SchurIrreducible (IsSplit IsUnram)
open Formalism.L2.Host (HChar IsUnitAt IsUnifAt atFin unif unif_spec aboveF upF)
open Neutral.B1 (finiteSingle localIdele)
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GlobalTheory.QuadSymbol (normGroup mem_normGroup_iff_form)
variable {v : HeightOneSpectrum (𝓞 F)} {w w' : HeightOneSpectrum (𝓞 E)}
variable {σ : E ≃ₐ[F] E} {δ : F} {b : Module.Basis (Fin 2) F E}
namespace GlobalTheory.LFun
theorem _root_.solution (h0 : b 0 = 1) (h1 : b 1 * b 1 = algebraMap F E δ)
    (hs : IsSquare (algebraMap F (Fv F v) δ)) (h : w.under (𝓞 F) = v) : w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  obtain ⟨s, hs⟩ : ∃ s, algebraMap E (w.adicCompletion E) (b 1) = complMap h s := by
    obtain ⟨s, hs⟩ := hs
    have e := congrArg (complMap h) hs
    rw [complMap_algebraMap, ← h1, map_mul, map_mul] at e
    rcases mul_self_eq_mul_self_iff.1 e with e | e
    · exact ⟨s, e⟩
    · exact ⟨-s, by rw [map_neg, e]⟩
  obtain ⟨π, hπ⟩ := w.valuation_exists_uniformizer E
  obtain ⟨a, ha⟩ : ∃ a, algebraMap E (w.adicCompletion E) π = complMap h a := by
    refine ⟨algebraMap F _ (b.repr π 0) + algebraMap F _ (b.repr π 1) * s, ?_⟩
    conv_lhs => rw [← b.sum_repr π]
    rw [Fin.sum_univ_two, h0, Algebra.smul_def, Algebra.smul_def, mul_one, map_add, map_mul, hs, map_add, map_mul,
      complMap_algebraMap, complMap_algebraMap]
  rw [← valued_alg, ha] at hπ
  have ha0 : a ≠ 0 := by
    rintro rfl
    rw [map_zero, map_zero] at hπ
    exact WithZero.exp_ne_zero hπ.symm
  rw [valued_complMap h ha0, ← WithZero.exp_log (x := Valued.v a) ((Valuation.ne_zero_iff _).2 ha0), ← WithZero.exp_nsmul,
    WithZero.exp_inj, nsmul_eq_mul] at hπ
  have := Int.eq_one_or_neg_one_of_mul_eq_neg_one hπ
  omega
end GlobalTheory.LFun
