-- Prove2me | solution 2 for GlobalTheory.BSP.HeightAprime.prime_l
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-06T15:04:19.795194+00:00
-- url     : https://prove2.me/submissions/862bf7c5-b4a3-422c-b0d0-b6b30c112741

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_1e.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsPowMemSpanCoeffPeriodPowStatement
import Definitions.hex_85.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AinfAdicTopologicalBasisOverBreuilKisinStatement
import Definitions.hex_6a.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsFrobeniusMatrixMulEqEPowOfPeriod
import Theorems.hex_bb.hex_6a.Thm_GlobalTheory_BSP_CoeffIdeal_prime_l

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
open Matrix
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.HeightAprime
theorem solution {l : ℕ} [Fact l.Prime] (a : ℕ) [NeZero a] : Prime (l : (Wq l a)⟦X⟧) := by
  first
  | exact GlobalTheory.BSP.CoeffIdeal.prime_l
  | exact GlobalTheory.BSP.CoeffIdeal.prime_l (l := l) (a := a)
  | exact GlobalTheory.BSP.CoeffIdeal.prime_l a
  | exact @GlobalTheory.BSP.CoeffIdeal.prime_l l _ a _
