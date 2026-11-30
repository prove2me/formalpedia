-- Prove2me | solution 1 for GlobalTheory.ConstRatio.ratio_large
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:31:31.773139+00:00
-- url     : https://prove2.me/submissions/b30376e8-fd39-440d-9544-79cdab85a94f

import Mathlib
import Definitions.hex_d5.hex_a9.Def_Formalism_LocalToGlobal_ProjectiveLattices_LocRingPf
import Definitions.hex_6a.hex_23.Def_Formalism_LocalToGlobal_ProjectiveLattices_CurveLoc
import Definitions.hex_10.hex_09.Def_ReciprocityTheory_SemistableReduction_AlgAll
import Definitions.hex_2a.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ValuationLifting_RApprox
import Definitions.hex_2c.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsRatioFormsAtPoints
import Theorems.hex_41.hex_dc.Thm_GlobalTheory_ConstRatio_deg_mul
import Theorems.hex_1a.hex_80.Thm_GlobalTheory_ConstRatio_deg_one
import Theorems.hex_1b.hex_97.Thm_GlobalTheory_ConstRatio_deg_wsmul
import Theorems.hex_76.hex_f5.Thm_GlobalTheory_ConstRatio_deg_mul_pow
import Theorems.hex_fd.hex_aa.Thm_GlobalTheory_ConstRatio_deg_mul_aeval

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open GlobalTheory GlobalTheory.ConstRatio
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} (X : PJ D B P j)
  {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
namespace GlobalTheory.ConstRatio
theorem _root_.solution {Ω : Type} [Field Ω] [Algebra B.KO Ω] (gF : X.Forms →ₐ[B.KO] Ω)
    (hB : CurveLoc.BirAt X N w gF) (k0 : Fin N) (hk0 : gF (X.inc wL (w k0)) ≠ 0) (a : Ω) :
    ∃ k : ℕ, ∀ m, k < m → ∃ n d : B.Cusp j (addL (wt0 D j) wL m),
      gF (X.inc _ d) ≠ 0 ∧ gF (X.inc _ n) = a * gF (X.inc _ d) := by
  obtain ⟨k, g, Pw, hPw, hne, he⟩ := hB a
  refine ⟨k, fun m hm => ?_⟩
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_lt hm
  have h1 : X.inc wL (w k0) * X.inc wL (w k0) ^ e ∈ Deg X wL (1 + e) :=
    deg_mul_pow X (deg_one X (w k0)) (deg_one X (w k0)) e
  have hd := deg_mul_aeval X w Pw hPw h1
  have hn := deg_mul X h1 (deg_wsmul X k g)
  have e1 : 1 + e + k = k + e + 1 := by ring
  rw [e1] at hd hn
  obtain ⟨d, hd⟩ := hd
  obtain ⟨n, hn⟩ := hn
  have hPv : gF (MvPolynomial.aeval (fun i => X.inc wL (w i)) Pw) =
      MvPolynomial.aeval (fun i => gF (X.inc wL (w i))) Pw :=
    MvPolynomial.comp_aeval_apply (fun i => X.inc wL (w i)) gF Pw
  refine ⟨n, d, ?_, ?_⟩
  · rw [hd, map_mul, map_mul, map_pow, hPv]
    exact mul_ne_zero (mul_ne_zero hk0 (pow_ne_zero _ hk0)) hne
  · rw [hd, hn, map_mul, map_mul gF _ (MvPolynomial.aeval _ Pw), hPv, ← he]
    ring
end GlobalTheory.ConstRatio
