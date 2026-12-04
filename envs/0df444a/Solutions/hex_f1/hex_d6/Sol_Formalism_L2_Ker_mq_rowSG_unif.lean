-- Prove2me | solution 1 for Formalism.L2.Ker.mq_rowSG_unif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:27:45.109409+00:00
-- url     : https://prove2.me/submissions/f6d9f8fc-7eca-4dfd-bfb4-6c9657463af3

import Mathlib
import Definitions.hex_2b.hex_6c.Def_Formalism_LocalToGlobal_KernelLattices_MuProd
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
import Definitions.hex_d9.hex_7d.Def_Formalism_LocalToGlobal_Columns_RowFormsSel
import Definitions.hex_18.hex_90.Def_Formalism_LocalToGlobal_Columns_ChainInst
import Definitions.hex_4d.hex_1b.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_LocalProductMeasures_MqRowSGUnif
import Theorems.hex_44.hex_7c.Thm_Formalism_L2_Ker_mq_split
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_Col_GSD_PosH_good
import Theorems.hex_ac.hex_e8.Thm_Formalism_L2_Col_SameAt_symm
import Theorems.hex_1a.hex_84.Thm_Formalism_L2_Col_ciQ_notMem_sq
import Theorems.hex_af.hex_56.Thm_Formalism_L2_Col_mem_QE
import Theorems.hex_9d.hex_ee.Thm_Formalism_L2_DIV_IsBaseChar_good
import Theorems.hex_f5.hex_d9.Thm_Formalism_L2_DIV_Tup_good
import Theorems.hex_51.hex_fe.Thm_Formalism_L2_DIV_d_other
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col
namespace Formalism.L2.Ker
theorem _root_.solution {X : Fields} {Pr : Primes X} {sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)} {S : Set ℕ}
    (mu : Tup X.F X.E X.K S) (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) :
    ∀ P : rowSG Pr sel mu, ((Col.qOf P.1 : ℕ) : 𝓞 X.E) ∉ P.1.asIdeal ^ 2 := by
  classical
  rintro ⟨P, hP⟩
  rcases Finset.mem_union.1 hP with h | h
  · exact ciQ_notMem_sq hX hPr h
  · obtain ⟨v, hv, rfl⟩ := (mem_QE sel mu P).mp h
    obtain ⟨⟨P1, P2, hne, hsp⟩, hd, -⟩ := mu.good hv
    show ((Ideal.absNorm (sel v).asIdeal : ℕ) : 𝓞 X.E) ∉ (sel v).asIdeal ^ 2
    by_cases h1 : sel v = P1
    · rw [h1]; exact mq_split hX.rankE hne hsp hd
    · by_cases h2 : sel v = P2
      · rw [h2]; exact mq_split hX.rankE hne.symm (by rw [hsp, mul_comm]) hd
      · exact absurd (hsel v) (d_other hsp h1 h2)
end Formalism.L2.Ker
