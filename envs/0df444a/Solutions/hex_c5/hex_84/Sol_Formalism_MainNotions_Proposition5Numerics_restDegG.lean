-- Prove2me | solution 1 for Formalism.MainNotions.Proposition5Numerics.restDegG
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T04:22:55.751488+00:00
-- url     : https://prove2.me/submissions/5035481d-2e36-4235-b6d3-d549dd514db9

import Definitions.hex_c2.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_HomCompRename
import Definitions.hex_fc.hex_70.Def_Formalism_SharpRestriction_GrowthBounds_DiagonalSupport_MembDegF
import Theorems.hex_43.hex_24.Thm_Formalism_MainNotions_Proposition5Numerics_normDeg_bigM
import Theorems.hex_9b.hex_74.Thm_Formalism_MainNotions_Proposition5Numerics_castVK_inj
import Theorems.hex_fb.hex_21.Thm_Formalism_MainNotions_Proposition5Numerics_toKK_support
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_76.hex_3a.Thm_Formalism_MainNotions_Pf14_asm
import Theorems.hex_ba.hex_47.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_monomial
import Theorems.hex_e2.hex_c1.Thm_Formalism_MainNotions_Proposition5Numerics_alg_identity
import Theorems.hex_40.hex_a0.Thm_Formalism_MainNotions_Proposition5Numerics_asm_support
import Theorems.hex_f9.hex_41.Thm_Formalism_MainNotions_Proposition5Numerics_homComp_rename
import Theorems.hex_fe.hex_01.Thm_Formalism_MainNotions_Proposition5Numerics_multideg_bigM
import Theorems.hex_44.hex_30.Thm_Formalism_MainNotions_Proposition5Numerics_ph_mem_pol
import Theorems.hex_7d.hex_72.Thm_Formalism_MainNotions_Proposition5Numerics_posTL_inj
import Theorems.hex_7b.hex_fd.Thm_Formalism_MainNotions_Proposition5Numerics_posTL_seg
import Theorems.hex_f3.hex_72.Thm_Formalism_MainNotions_Proposition5Numerics_posTL_surj
import Theorems.hex_02.hex_2b.Thm_Formalism_MainNotions_Proposition5Numerics_support_of_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.Proposition5Numerics
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.SourceCleaning Formalism.MainNotions.Pf14 Formalism.MainNotions.PlaneGramData Formalism.MainNotions.TestSideCounting Formalism.MainNotions.TestSideWords
open Formalism.MainNotions.G.WittFrameLocaliserOrders Formalism.MainNotions.G.symbolGeneratorData
namespace Formalism.MainNotions.Proposition5Numerics
theorem _root_.solution : RestDegG := by
  intro p _ n' r K m _ _ _ O _ _ _ _ hk Fr TT L₁ L₂ N₁ G' deg d Y cP hM J _ Dt dPl dNo ka rho No Go hMH δ _
  have hV : Fr.Valid L₁ N₁ := hM.frames.2.1
  have hr : 1 ≤ r := le_trans (by norm_num) hM.two_le_r
  have hJ : J = Fr.J := hMH.1.1.1
  have hnL : ∀ j, Dt.nL j = (Fr.LLset (segZ j)).card := hMH.1.1.2.1
  have hinj := posTL_inj Fr hV hr hJ hnL
  have hsurj := posTL_surj Fr hV hr hJ hnL
  have htop : ∀ x : TL J Dt.nL r, posOf n' (posTL Fr x) ∈ Fr.TT := fun x => (posTL_seg Fr hV hr hnL x).2.2
  obtain ⟨Go', hsub, hren⟩ := homComp_rename (fun v : ML J Dt.nL r × Fin r => (mlPos Fr Dt.nL v.1, v.2)) δ Go
  have e : homComp δ (xiPl Fr O Dt.nL Go) = xiPl Fr O Dt.nL Go' := hren.symm
  rw [e]
  have hid : toKK hk (monomial (labO Fr K Dt.nL rho) 1 *
      (PhiPl Fr p O K J (xiPl Fr O Dt.nL Go') * PhiNo Fr p O K J (xiNo Fr O K Dt.nL No))) =
    asm Fr p O hk Dt.nL rho (Dt.ph (MvPolynomial.map (algebraMap O (KK O)) Go'))
      (MvPolynomial.map (algebraMap O (KK O)) No) :=
    alg_identity p O hk Fr Dt hV hr hJ hMH.1.1.2.2.2.2.1 rho No Go'
  have hA : Dt.ph (MvPolynomial.map (algebraMap O (KK O)) Go') ∈ Pol (KK O) r dPl := by
    rw [← hMH.1.1.2.2.2.1]
    refine ph_mem_pol Dt _ fun mo hmo => hMH.2.2.2.2 mo (hsub ?_)
    rwa [support_of_map] at hmo
  have hN : MvPolynomial.map (algebraMap O (KK O)) No ∈ Pol (KK O) K dNo := hMH.2.2.1.2.1
  have hAd := (mem_restrictSupport_iff (KK O)).1 hA
  have hNd := (mem_restrictSupport_iff (KK O)).1 hN
  refine ⟨?_, oOf Fr p Dt.nL rho dPl dNo, ?_⟩
  · rw [hid]
    unfold HasMultideg Pol
    rw [mem_restrictSupport_iff]
    intro mm hmm
    obtain ⟨bp, hbp, bn, hbn, rfl⟩ := asm_support Fr p O hk Dt.nL rho _ _ mm hmm
    exact multideg_bigM Fr p hk Dt.nL hinj hsurj htop d hM.d_off rho dPl dNo hMH.2.1 bp bn (hAd hbp) (hNd hbn)
  · intro mm hmm
    have h1 := toKK_support hk _ mm hmm
    rw [hid] at h1
    obtain ⟨bp, hbp, bn, hbn, h2⟩ := asm_support Fr p O hk Dt.nL rho _ _ _ h1
    refine normDeg_bigM Fr p hk Dt.nL hinj htop rho dPl dNo bp bn (hAd hbp) (hNd hbn) mm fun v => ?_
    rw [← h2, Finsupp.mapDomain_apply (castVK_inj hk)]
end Formalism.MainNotions.Proposition5Numerics
