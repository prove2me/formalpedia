-- Prove2me | solution 1 for P2M_Formalism_L2_Pj_LiftModel_hd_mul_e__667be2675e64
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:02:10.743131+00:00
-- url     : https://prove2.me/submissions/ac401423-56b1-4cbf-ab81-0eb2a2e27ed5

import Definitions.hex_98.hex_68.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftCurveSt
import Definitions.hex_9d.hex_c3.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftSec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Gaps.EtaleWeightGaps NumberField IsDedekindDomain Finset
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ} {X : PJ D B P j} {E : PtExt X} {hM : IntAtExt X E}
  {ka wL wF : WeightFamilies.Wt D j} {G : GlobalFamilyData (xplus X E hM) ka wL wF} {la : HeightOneSpectrum (𝓞 B.KO)}
  {y : PtsG G la → E.Pt' la} {hs : ∀ ζ, SecPt ζ (y ζ)} {g0 : B.Cusp j wF} {T : ℕ}
open Formalism.L2.Pj.LiftModel
variable (M : LiftModel G la y hs g0 T)
namespace Formalism.L2.Pj.LiftModel
theorem _root_.solution (β : Idx D j G.N →₀ ℕ) (r : M.Λ) : M.hd β (r * M.e') = M.hd β r * M.e' := by
  rw [M.hd_mul, sum_eq_single (β, 0)]
  · rw [M.hd_zero]
  · intro q hq hne
    have h12 := mem_antidiagonal.1 hq
    have h2 : q.2 ≠ 0 := by
      intro h
      apply hne
      exact Prod.ext (by rw [← h12, h, add_zero]) h
    rw [M.e'_hd _ h2, mul_zero]
  · intro h
    exact absurd (mem_antidiagonal.2 (add_zero β)) h
end Formalism.L2.Pj.LiftModel
