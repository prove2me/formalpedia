-- Prove2me | solution 1 for GlobalTheory.RowIndex.entry_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:30:36.303575+00:00
-- url     : https://prove2.me/submissions/12744353-f297-4719-811c-3a04b76757d6

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_03.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IntAfApproxInterUnitConj
import Definitions.hex_f8.hex_96.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AdelicLatticeSelfDualHermitian
import Definitions.hex_16.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExtIdMulSupNatCastConj
import Definitions.hex_20.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsProdLeOfIsRadical
import Definitions.hex_2a.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CardLatticeQuotPrime
import Definitions.hex_10.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsPrimeIdempotentIntegralAdeles
import Definitions.hex_e8.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulVecMemConjSmulOfAdjoint
import Definitions.hex_85.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsChoiceOfIdem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.S GlobalTheory.RowLev GlobalTheory.RowLev.Inhab NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct Classical
noncomputable section
open GlobalTheory GlobalTheory.RowIndex
variable {I : AutInst}
namespace GlobalTheory.RowIndex
theorem _root_.solution {N p : ℕ} {w : HeightOneSpectrum (𝓞 I.E)} (fr : PlFrame I N p w) (b : Fin N → I.Lf)
    (hb : ∀ j, fr.c (b j) = Pi.single j 1) {x : I.Gf} (hx : x ∈ I.Kset) {M : Matrix (Fin N) (Fin N) (ZMod p)}
    (hM : fr.ActsAs x M) (i j : Fin N) : M i j = fr.c (latEnd hx (b j)) i := by
  have := hM (b j) (mulVec_mem hx (b j).2)
  rw [hb, Matrix.mulVec_single_one] at this
  exact (congrFun this i).symm
end GlobalTheory.RowIndex
