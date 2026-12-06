-- Prove2me | solution 1 for GlobalTheory.MomT.FromComb.coefIn_Wop
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:15:12.803606+00:00
-- url     : https://prove2.me/submissions/8fe6b374-4308-4507-90bc-cd414f089c9d

import Mathlib
import Definitions.hex_83.hex_14.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_JetMomEquiv
import Definitions.hex_03.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_VacuumEntireAndNormalizedJetsAlgebraic
import Definitions.hex_c1.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAll
import Definitions.hex_69.hex_79.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_WopAddLattice
import Definitions.hex_95.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsCoprimeMulIntegral
import Definitions.hex_ad.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsRatNear
import Definitions.hex_64.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsContinuousCharacter
import Definitions.hex_e4.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AlgEntireTranslate
import Definitions.hex_63.hex_77.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsTraceOne
import Definitions.hex_3f.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_JetGauges_MomentCombSplitting
import Definitions.hex_47.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TranslateMomentsAllOfJetMomR
import Theorems.hex_c5.hex_46.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_IO_U_diff
import Theorems.hex_79.hex_7b.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_hermitian_form_integral_values
import Theorems.hex_82.hex_53.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_TA_transl
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_la_le_sat
import Theorems.hex_d4.hex_a3.Thm_GlobalTheory_Mem_Col2_JetAlgebraic_ta_thMoved
import Theorems.hex_7d.hex_76.Thm_GlobalTheory_MomT_FromComb_chiFac_mem
import Theorems.hex_30.hex_f3.Thm_GlobalTheory_NormalisedTranslate_delta_ne_zero
import Theorems.hex_27.hex_0e.Thm_GlobalTheory_NormalisedTranslate_wPh_mem
import Theorems.hex_7a.hex_ad.Thm_GlobalTheory_ThetaAlgebraic_sat_of_nsmul
import Theorems.hex_85.hex_eb.Thm_GlobalTheory_ThetaConj_taylor_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.ParabolicPointMembership GlobalTheory.PlaceComponents GlobalTheory.QuadSubfield
open Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open GlobalTheory GlobalTheory.MomT GlobalTheory.MomT.FromComb
variable {D : D7} {p : ℕ} [Fact p.Prime] (lam : Qbar →+* ℂ_[p])
variable {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ} {L : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
  {L' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
theorem solution (B : Base D cc δ) {χ : IdE D → ℂ} (hcc : IsCurveIdeal D cc) (hδ : IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hχ : IsChi D χ)
    (hA : admitted D N N' L L') {t y : VC D N N'} {n₀ n : ℕ} (h0 : 0 < n₀) (ht : n₀ • t ∈ La D (tor0 D cc δ) L L')
    (hy : p ^ n • y ∈ La D (tor0 D cc δ) L L') :
    CoefIn D (Wop D (tor0 D cc δ) p y (U D (tor0 D cc δ) t (B.eNat χ N N' L L'))) Qbar := by
  have hp := (Fact.out : p.Prime)
  have hC : StandardLatticesGL3.Crv D cc δ := ⟨hcc, hδ⟩
  have hs := GlobalTheory.Mem.Col2.JetAlgebraic.la_le_sat hC hA.2.2.1 hA.2.2.2
  have hT := (GlobalTheory.Mem.Col2.JetAlgebraic.ta_thMoved B hC hA.2.2.1 hA.2.2.2).transl hC
    (GlobalTheory.ThetaAlgebraic.sat_of_nsmul h0 (hs ht))
  have e : Wop D (tor0 D cc δ) p y (U D (tor0 D cc δ) t (B.eNat χ N N' L L')) =
      fun z => (wPh D (tor0 D cc δ) p y * Base.chiFac χ N N' L L') *
        U D (tor0 D cc δ) y (U D (tor0 D cc δ) t (B.thMoved N N' L L')) z := by
    funext z
    simp only [Wop, U, Base.eNat]
    ring
  intro α
  rw [e, GlobalTheory.ThetaConj.taylor_mul D _ (IO.U_diff _ _ hT.1)]
  exact mul_mem (mul_mem (GlobalTheory.NormalisedTranslate.wPh_mem _
    (hermitian_form_integral_values D cc hcc δ hδ (GlobalTheory.NormalisedTranslate.delta_ne_zero B) N N' L L' hA) hp hy) (chiFac_mem hχ hA))
    (hT.2 y (GlobalTheory.ThetaAlgebraic.sat_of_nsmul (pow_pos hp.pos n) (hs hy)) α)
