-- Prove2me | solution 1 for GlobalTheory.ToricDistribution.trivOnF_of_corr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:15:19.522857+00:00
-- url     : https://prove2.me/submissions/0bb59556-e405-41ad-ab8e-c2145189d7f5

import Mathlib
import Definitions.hex_11.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ResFinEqOneOfAway
import Definitions.hex_ee.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PlacesBelowSplitCoprimeConductorOfAdmissible
import Definitions.hex_b2.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedEqOneOfLe
import Definitions.hex_61.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_AddCharTrivialIntegralFiniteAdeleMul
import Definitions.hex_7f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitaryRationalInfTypeSubgroupAndInfTypeUnique
import Definitions.hex_ea.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsHeckeLOfHasInf
import Theorems.hex_f5.hex_52.Thm_GlobalTheory_ToricDistribution_host_unram
import Theorems.hex_3d.hex_65.Thm_GlobalTheory_ToricDistribution_exists_exponent
import Theorems.hex_f5.hex_c8.Thm_Formalism_FrobeniusOrbits_isCMField_hostE
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_d1.hex_56.Thm_Formalism_HC_HostAx_isCMField_hostE
import Theorems.hex_f5.hex_7f.Thm_Formalism_HC_HostRaw_conj_conj
import Theorems.hex_fe.hex_0a.Thm_Formalism_L2_Host_HChar_resInf_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_90.hex_8b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnitaryHeckeCharacterIdele_conj_conj
import Theorems.hex_88.hex_7f.Thm_GlobalTheory_ToricDistribution_Corr_pow
import Theorems.hex_f4.hex_d7.Thm_GlobalTheory_ToricDistribution_locInf_of_pow
import Theorems.hex_70.hex_22.Thm_GlobalTheory_ToricDistribution_resFin_of_anti


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ReciprocityTheory.Gal Formalism.ConjugateSelfDual Formalism.BasicNotions Formalism.MainNotions GlobalTheory.CMVal GlobalTheory.HeckeGal GlobalTheory.ToricDenom
open GlobalTheory GlobalTheory.ToricDistribution
variable {D : D7} {N : NData D.R D.host D.what₂} (X : NTw D.R D.host D.what₂ D.LL0 N)
variable {X} {i : X.Tw} {Q : Finset (HeightOneSpectrum (𝓞 D.host.E))}
  {art : Ideles D.host.E →* Gab D.host.E N.Om} {r : X.RCG i Q →* ℂˣ} {ξ : HChar D.host.E}
namespace GlobalTheory.ToricDistribution
theorem _root_.solution (ha : IsGlobalArtin art) (h : Corr art (r.comp (X.art i Q)) ξ) : TrivOnF ξ := by
  have : IsCMField D.host.E := D.host.isCMField_hostE
  obtain ⟨n, hn⟩ := exists_exponent X i Q
  have hp := h.pow (m := X.l i ^ n) fun σ => by rw [MonoidHom.comp_apply, ← map_pow, hn, map_one]
  obtain ⟨j, hj⟩ := X.cc_cm.1
  refine ⟨resFin_of_anti (IsCMField.complexConj D.host.E) (Algebra.IsQuadraticExtension.finrank_eq_two _ _)
    (IsCMField.complexConj_ne_one _) host_unram (cc := X.cc) (fun x => j.injective ?_) (fun x => j.injective ?_) ha h
    (fun g g' hg => ?_), fun w k => ?_⟩
  · rw [hj]
    exact (IsCMField.complexEmbedding_complexConj D.host.E (j.comp (algebraMap D.host.E N.Om)) x).symm
  · rw [hj, hj, Complex.conj_conj]
  · rw [MonoidHom.comp_apply, X.art_anti i Q g g' hg, map_inv, MonoidHom.comp_apply]
  · rw [Formalism.L2.Host.HChar.resInf_apply]
    exact Finset.prod_eq_one fun w' _ => locInf_of_pow (pow_ne_zero _ (X.lPrime i).out.ne_zero) hp w' _
end GlobalTheory.ToricDistribution
