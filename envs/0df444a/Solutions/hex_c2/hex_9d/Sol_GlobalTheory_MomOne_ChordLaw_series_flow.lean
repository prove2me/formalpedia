-- Prove2me | solution 1 for GlobalTheory.MomOne.ChordLaw.series_flow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T20:38:24.060862+00:00
-- url     : https://prove2.me/submissions/cdcdae78-7d0a-473c-af08-70a41971a44e

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
import Definitions.hex_33.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CpTransportedTaylorSeriesInChartRingHomLaws
import Definitions.hex_22.hex_f3.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_NodalSeriesPeriods
import Definitions.hex_1a.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_NatCastMulCoeffOfPderivEq
import Definitions.hex_c2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsFormalGroupAdd
import Theorems.hex_ee.hex_e8.Thm_GlobalTheory_MomOne_ChordLaw_map_eqn
import Theorems.hex_99.hex_ff.Thm_GlobalTheory_MomOne_ChordLaw_map_fu
import Theorems.hex_35.hex_7c.Thm_GlobalTheory_MomOne_TaylorRead_hat_laws
import Theorems.hex_74.hex_f8.Thm_GlobalTheory_MomOne_uw_elliptic_flow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.ChordLaw
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.ChordLaw
theorem _root_.solution (M : Mdl q) (h : M.Ok) :
    constantCoeff (hat M.ι X M.u) = 0 ∧ constantCoeff (hat M.ι X M.w) = 0 ∧
    eqn (M.W.map C) (hat M.ι X M.u) (hat M.ι X M.w) = 0 ∧
    derivative ℂ_[q] (hat M.ι X M.u) = C (M.ι M.c) * fu (M.W.map C) (hat M.ι X M.u) (hat M.ι X M.w) := by
  obtain ⟨-, -, -, -, u0, w0, -, -, hs⟩ := uw_elliptic_flow q M h
  obtain ⟨au, aw, -, -, -, hev⟩ := hs 0 (Or.inl M.L.lattice.zero_mem)
  obtain ⟨l1, l2, -, l4, l5, -⟩ := TaylorRead.hat_laws q M.ι X constantCoeff_X
  set V : WeierstrassCurve anRing := M.W.map (anConst.comp (M.ι.symm : ℂ_[q] →+* ℂ)) with hV
  have hc : ∀ c, tayHom M.ι (anConst c) = C (M.ι c) := l2
  have hmap : V.map (tayHom M.ι) = M.W.map C := by
    rw [hV, WeierstrassCurve.map_map]
    congr 1
    ext1 r
    simp [hc]
  have e1 := map_eqn (tayHom M.ι) V ⟨M.u, au⟩ ⟨M.w, aw⟩
  have e2 := map_fu (tayHom M.ι) V ⟨M.u, au⟩ ⟨M.w, aw⟩
  rw [hmap] at e1 e2
  refine ⟨by rw [l4, u0, map_zero], by rw [l4, w0, map_zero], ?_, ?_⟩
  · refine e1.symm.trans (Eq.trans ?_ (map_zero (tayHom M.ι)))
    refine (l1 _ _ (eqn V ⟨M.u, au⟩ ⟨M.w, aw⟩).2 (0 : anRing).2).2.2.1 ?_
    filter_upwards [nhdsWithin_le_nhds hev] with z hz
    have := hz.1
    simp [eqn, hV, anConst]
    linear_combination -this
  · rw [l5 _ au, derivative_X, one_mul, ← hc]
    refine Eq.trans ?_ ((map_mul _ _ _).trans (congrArg _ e2))
    refine (l1 _ _ au.deriv (anConst M.c * fu V ⟨M.u, au⟩ ⟨M.w, aw⟩).2).2.2.1 ?_
    filter_upwards [nhdsWithin_le_nhds hev] with z hz
    exact hz.2.1
end GlobalTheory.MomOne.ChordLaw
