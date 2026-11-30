-- Prove2me | solution 1 for GlobalTheory.Mem.NormOneIdeal.val_det_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T03:45:59.367693+00:00
-- url     : https://prove2.me/submissions/592700b9-ca2c-40be-978b-189cfe7ad086

import Mathlib
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_fd.hex_71.Def_Formalism_LocalToGlobal_HermitianColumns_HermCols
import Definitions.hex_df.hex_1f.Def_Formalism_SharpRestriction_GlobalSchurBounds_TaylorLogMetric
import Definitions.hex_0a.hex_2f.Def_Formalism_SharpRestriction_GlobalSchurBounds_GL3Theta
import Definitions.hex_a6.hex_64.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitaryTo
import Definitions.hex_52.hex_59.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsRationalUnitaryDeterminantMapRationalUnitary
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_ee.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKDSupUnitIdlIff
import Definitions.hex_15.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdFNonnegOfIsInteger
import Definitions.hex_b0.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OrdSubDetSubSelfDual
import Definitions.hex_3d.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFiniteAdeleBaseChangeEquiv
import Definitions.hex_d6.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPowEqSpanNormOne
import Definitions.hex_b1.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanValuationLe
import Definitions.hex_e0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RelDetAdelicOfPinned
import Theorems.hex_c8.hex_1d.Thm_GlobalTheory_Mem_NormOneIdeal_detFI_ne_zero
import Theorems.hex_7a.hex_2f.Thm_GlobalTheory_Mem_Chr_det_mem_detSub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.FrobeniusOrbits Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.Mem.Chr
open GlobalTheory.Mem.Chr.IdlFact GlobalTheory.Mem.Chr.DetOrd WithZero
open scoped nonZeroDivisors TensorProduct
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.NormOneIdeal
variable {L : Type} [Field L] [NumberField L]
variable {N : ℕ}
namespace GlobalTheory.Mem.NormOneIdeal
theorem _root_.solution {M : Submodule (𝓞 L) (Fin N → L)} (h : M.FG)
    (hs : Submodule.span L (M : Set (Fin N → L)) = ⊤) (w : HeightOneSpectrum (𝓞 L)) {x : Fin N → Fin N → L}
    (hx : ∀ i, x i ∈ M) : w.valuation L (Matrix.of x).det ≤ exp (-FractionalIdeal.count L w (detFI M h)) :=
  (GlobalTheory.Idele.mem_iff_valuation_le (detFI_ne_zero h hs) _).1 (det_mem_detSub x hx) w
end GlobalTheory.Mem.NormOneIdeal
