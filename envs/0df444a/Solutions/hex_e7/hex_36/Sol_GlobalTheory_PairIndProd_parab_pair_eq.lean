-- Prove2me | solution 1 for GlobalTheory.PairIndProd.parab_pair_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:47:39.253913+00:00
-- url     : https://prove2.me/submissions/9cfaacac-5e62-4604-90cc-4c9fe98676ad

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_99.hex_b9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsGenericIffIsGenericFor_8a4406ca3ef79c9c
import Definitions.hex_ca.hex_df.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StrongMultiplicityOne_59bf7b91776426f4
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_a6.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviBlockSizesSum
import Definitions.hex_52.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSkewSignature
import Definitions.hex_3b.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsSplitChartSplitChart
import Definitions.hex_ca.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasureFundDomLtTop
import Definitions.hex_77.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripSizesSum
import Definitions.hex_4d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairInducedEquivProd
import Theorems.hex_9f.hex_dd.Thm_GlobalTheory_PairIndProd_pairPlace_zero
import Theorems.hex_b2.hex_3f.Thm_GlobalTheory_PairIndProd_pairPlace_one
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_85.hex_8c.Thm_GlobalTheory_SmGL_JacquetFiniteLength_two
import Theorems.hex_06.hex_9a.Thm_GlobalTheory_SmGL_mem_parab_two


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
  GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability GlobalTheory.CuspBlock GlobalTheory.LFun.SplitTie
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.PairIndProd
open GlobalTheory.SmGL GlobalTheory.PRep
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  (b' : Fin 2 → ℕ)
namespace GlobalTheory.PairIndProd
theorem _root_.solution :
    parab k (GlobalTheory.LeviBlockExponent.pairPlace b' (rfl : b' 0 + b' 1 = _)) =
      parab k (two (stdSum (rfl : b' 0 + b' 1 = _))) := by
  ext g
  rw [mem_parab_iff, mem_parab_two]
  constructor
  · intro h j i
    have := h 1 0 j i (by decide)
    rwa [pairPlace_one, pairPlace_zero, two_true, two_false] at this
  · intro h a c i j hca
    fin_cases a <;> fin_cases c
    · exact absurd hca (by decide)
    · exact absurd hca (by decide)
    · have := h i j
      rw [← two_true, ← two_false, ← pairPlace_one, ← pairPlace_zero] at this
      exact this
    · exact absurd hca (by decide)
end GlobalTheory.PairIndProd
