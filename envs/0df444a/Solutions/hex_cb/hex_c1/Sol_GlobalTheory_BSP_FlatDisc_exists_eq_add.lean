-- Prove2me | solution 1 for GlobalTheory.BSP.FlatDisc.exists_eq_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:16:00.980535+00:00
-- url     : https://prove2.me/submissions/391049ad-ba24-404f-84b7-1e8f9b09e8c8

import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_c7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BreuilKisinFlatRadiusIdealFacts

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
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.FlatDisc
variable {l : ℕ} [hl : Fact l.Prime] {K : FinExt l}
namespace GlobalTheory.BSP.FlatDisc
theorem _root_.solution (bk : BK K) : ∃ Q : Polynomial (Wq l bk.a),
    bk.Ep = Polynomial.X ^ bk.Ep.natDegree + Polynomial.C (l : Wq l bk.a) * Q := by
  have hd : ∀ i ∈ Finset.range bk.Ep.natDegree, ∃ c, bk.Ep.coeff i = (l : Wq l bk.a) * c :=
    fun i hi => bk.dvd_coeff i (Finset.mem_range.1 hi)
  choose d hd using hd
  refine ⟨∑ i ∈ (Finset.range bk.Ep.natDegree).attach, Polynomial.C (d i.1 i.2) * Polynomial.X ^ i.1, ?_⟩
  refine bk.monic.as_sum.trans (congrArg (Polynomial.X ^ bk.Ep.natDegree + ·) ?_)
  rw [Finset.mul_sum, ← Finset.sum_attach]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hd i.1 i.2, Polynomial.C_mul, mul_assoc]
end GlobalTheory.BSP.FlatDisc
