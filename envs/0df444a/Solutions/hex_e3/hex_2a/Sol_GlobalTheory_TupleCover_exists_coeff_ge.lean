-- Prove2me | solution 1 for GlobalTheory.TupleCover.exists_coeff_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T03:43:47.032644+00:00
-- url     : https://prove2.me/submissions/b09a6083-f4f9-4d2d-b59e-56afc6f4a3f1

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_ac.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsSecCharVal
import Definitions.hex_4b.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PowClassNumberIntegral
import Definitions.hex_14.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsDeltaDatLargeCoeff
import Definitions.hex_99.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_MemRangeOfIsAlgebraicRatFun
import Definitions.hex_5e.hex_76.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsAlgebraMapOfSigRFixed
import Definitions.hex_be.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHalfOfBasePins
import Definitions.hex_d8.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TameHeckeCharTrivialOnFiniteUnitsCongOneStatement
import Definitions.hex_97.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdelicCharacterPowEqOneFiniteIdelesOfOrderDvdStatement
import Definitions.hex_8e.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeCharEqOneOfTrivialFinitePartOneStatement
import Definitions.hex_66.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNthRootIdeleFinitePartOneStatement
import Definitions.hex_e5.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdelicCharacterTrivialBaseFiniteIdelesStatement
import Definitions.hex_55.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFiniteIdeleCharAtDeterminantRootsStatement
import Definitions.hex_9f.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtDetRootCongOneOddEqOneStatement
import Definitions.hex_15.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCoversOfHalves
import Theorems.hex_05.hex_db.Thm_GlobalTheory_AbLaw_SecOnR_smul_def
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_a2.hex_44.Thm_GlobalTheory_exists_coeff_containing
import Theorems.hex_6b.hex_88.Thm_ReciprocityTheory_AnForm_R_WData_image
import Theorems.hex_e1.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_mul_mem
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Pj Formalism.IndefR.Links Formalism.L2.JoinChr Formalism.L2.Host
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TupleCover
open ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.Member GlobalTheory.CoverHalf Formalism.IndefR.FWT Formalism.L2.DIV
namespace GlobalTheory.TupleCover
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} (l : Level H)
    (K : IntermediateField ℚ ℂ) [FiniteDimensional ℚ K] : ∃ c : Coeff l, K ≤ c.F := by
  classical
  let b := Module.finBasis ℚ K
  obtain ⟨c₀, hc₀⟩ := GlobalTheory.exists_coeff_containing E H l (Finset.univ.image fun i => (b i : ℂ)) (by
      intro z hz
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hz
      exact (Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (b i)).algHom K.val)
  refine ⟨c₀, fun x hx => ?_⟩
  have e := congrArg K.val (b.sum_repr ⟨x, hx⟩)
  rw [map_sum] at e
  change _ = x at e
  rw [← e]
  refine sum_mem fun i _ => ?_
  rw [Algebra.smul_def, map_mul, eq_ratCast, map_ratCast]
  exact mul_mem (SubfieldClass.ratCast_mem c₀.F _) (hc₀ _ (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
end GlobalTheory.TupleCover
