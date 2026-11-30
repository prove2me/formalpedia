-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.PB.isBlockDiag_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T01:38:51.837874+00:00
-- url     : https://prove2.me/submissions/a154caf8-d373-4f55-ac86-8f1202469b5b

import Mathlib
import Definitions.hex_d3.hex_db.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_GenericBlockMatrixIsBlockDiag
import Definitions.hex_c7.hex_ba.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_CauchyBinet
import Definitions.hex_ee.hex_c3.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_IsBlockDiagMapGenBlock

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.PB
open ReciprocityTheory.ChartRestriction.G.Geo MvPolynomial
variable {N : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.PB
theorem _root_.solution {F : Type} [Field F] {j : ℕ} {T : Matrix (Fin N) (Fin N) F} (hT : IsBlockDiag j T)
    (hd : T.det ≠ 0) : IsBlockDiag j T⁻¹ := by
  classical
  haveI : Invertible T := Matrix.invertibleOfIsUnitDet T (isUnit_iff_ne_zero.mpr hd)
  have h1 : T.BlockTriangular (fun a : Fin N => if (a : ℕ) < N - j then 0 else 1) := by
    intro a b hab
    refine hT a b fun hiff => ?_
    simp only [hiff] at hab
    exact lt_irrefl _ hab
  have h2 : T.BlockTriangular (fun a : Fin N => if (a : ℕ) < N - j then 1 else 0) := by
    intro a b hab
    refine hT a b fun hiff => ?_
    simp only [hiff] at hab
    exact lt_irrefl _ hab
  have i1 := Matrix.blockTriangular_inv_of_blockTriangular h1
  have i2 := Matrix.blockTriangular_inv_of_blockTriangular h2
  intro a b hab
  by_cases ha : (a : ℕ) < N - j
  · have hb : ¬ (b : ℕ) < N - j := fun hb => hab (iff_of_true ha hb)
    refine i2 ?_
    simp [ha, hb]
  · have hb : (b : ℕ) < N - j := by
      by_contra hb
      exact hab (iff_of_false ha hb)
    refine i1 ?_
    simp [ha, hb]
end GlobalTheory.CompanionTheory.Ar.PB
