-- Prove2me | solution 1 for Formalism.L2.DIV.CyclotomicLifting.xq_rat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:01:45.599099+00:00
-- url     : https://prove2.me/submissions/57896b4a-d9fc-4697-8c87-98ade2c676fb

import Mathlib
import Definitions.hex_dd.hex_d9.Def_Formalism_LocalToGlobal_Divisibility_LiftLat
import Definitions.hex_72.hex_24.Def_Formalism_LocalToGlobal_Divisibility_RowLatLemmas
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6b.hex_19.Def_Formalism_LocalToGlobal_Divisibility_FramesLemmas
import Definitions.hex_a1.hex_60.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ConjugateWeightLatticeOfGeneral
import Definitions.hex_33.hex_5b.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_CommutingTwist
import Definitions.hex_dc.hex_f7.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ClassSumDualGeOfFamily
import Definitions.hex_78.hex_6c.Def_Formalism_HermitianLattices_HermitianLatticesProofs_IndexBasic
import Definitions.hex_ae.hex_d2.Def_Formalism_HermitianLattices_HermitianLatticesProofs_DualLattice
import Definitions.hex_4e.hex_83.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_RamBasic
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Theorems.hex_4b.hex_37.Thm_Formalism_L2_DIV_CyclotomicLifting_hv_spec
import Theorems.hex_6d.hex_32.Thm_Formalism_L2_DIV_CyclotomicLifting_zE_inj
import Theorems.hex_7a.hex_2e.Thm_Formalism_L2_DIV_CyclotomicLifting_pq_orth
import Theorems.hex_fb.hex_07.Thm_Formalism_DivisionValues_ConjugateWeightGram_isCMSub_cmMax
import Theorems.hex_9e.hex_e5.Thm_Formalism_DivisionValues_ConjugateWeightGram_star_mem_cmMax
import Theorems.hex_07.hex_32.Thm_Formalism_L2_DIV_quotEqRestrRat
import Theorems.hex_fa.hex_7d.Thm_Formalism_L2_DIV_restrFrameRatHerm
import Theorems.hex_ed.hex_9b.Thm_Formalism_L2_DIV_star_mem_cmMax
import Theorems.hex_d0.hex_ce.Thm_Formalism_L2_DIV_subE_rat


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Polynomial
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.DIV
open Formalism.DivisionValues Formalism.L2.Indef
open Formalism.L2.DIV.CyclotomicLifting
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}
  {B : BlockDat K G Pl0} {ℓ : Lvl K G} {Z : Submodule K B.S.Forms} {v0 : InfinitePlace K} {s : ℕ}
namespace Formalism.L2.DIV.CyclotomicLifting
theorem _root_.solution (h : BlockHyp B ℓ v0 s) (hr : SubHasRatBasis (B.Z0 ℓ Z)) :
    IsRatHerm (cmMax K) (B.HZ ℓ Z) (B.XQ ℓ Z) := by
  have hE : ∀ i a, B.zE ℓ Z i a ∈ cmMax K := fun i a => subE_rat (B.Z0 ℓ Z) hr i a
  have e : B.XQ ℓ Z = restrFrame (B.zE ℓ Z) (B.HV ℓ) :=
    quotEqRestrRat K (cmMax K) ConjugateWeightGram.isCMSub_cmMax _ _ (B.HV ℓ) (hv_spec h).2.2 (B.zE ℓ Z) (B.Pq ℓ Z) hE
      (pq_orth (Z := Z) h)
  rw [e]
  exact (restrFrameRatHerm K (cmMax K) ConjugateWeightGram.isCMSub_cmMax (fun a ha => ConjugateWeightGram.star_mem_cmMax ha) _ _ (B.HV ℓ)
    (hv_spec h).2.1 (hv_spec h).2.2 (B.zE ℓ Z) zE_inj hE).1
end Formalism.L2.DIV.CyclotomicLifting
