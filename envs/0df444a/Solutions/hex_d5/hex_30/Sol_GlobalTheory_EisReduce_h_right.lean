-- Prove2me | solution 1 for GlobalTheory.EisReduce.h_right
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-08T05:42:22.853408+00:00
-- url     : https://prove2.me/submissions/d220899e-f360-4022-89e5-dc6ef1947ec1

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_8d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSqFundamentalDomain
import Definitions.hex_24.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfSig
import Definitions.hex_f2.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerFiniteIndexChainStatement
import Definitions.hex_74.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IwasawaHeightAdaptedLatticeStatement
import Definitions.hex_aa.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRhoOfCore
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
noncomputable section
open GlobalTheory GlobalTheory.EisReduce
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.SquareIntegrability
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {x : Matrix (Fin n) (Fin 1) E}
  {L : Submodule (𝓞 E) (Fin n → E)} {a : GL (Fin n) (AF F ⊗[F] E)} {h : GAd σ J → ℝ}
namespace GlobalTheory.EisReduce
theorem _root_.solution (hh : IsIwaHtG σ J x L a h) (g : GAd σ J) {m : GAd σ J} (hm : m ∈ levelAll σ J L a) :
    h (g * m) = h g := by
  obtain ⟨q, l, hq, k, hk, rfl⟩ := hh.1 g
  rw [mul_assoc, hh.2 q l hq _ (mul_mem hk hm), hh.2 q l hq k hk]
end GlobalTheory.EisReduce
