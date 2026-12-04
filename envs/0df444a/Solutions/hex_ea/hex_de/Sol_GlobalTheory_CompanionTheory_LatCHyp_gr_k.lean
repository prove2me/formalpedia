-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatCHyp.gr_k
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T15:47:05.793856+00:00
-- url     : https://prove2.me/submissions/22762dcb-0bb4-47d2-a03d-f1247be1be99

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_85.hex_7c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsAdicCompleteOfEquiv
import Theorems.hex_e1.hex_bb.Thm_GlobalTheory_CompanionTheory_LatCHyp_xi_dvd_fontaine_t
import Theorems.hex_2a.hex_d3.Thm_GlobalTheory_CompanionTheory_LatCHyp_xiB_ne_zero
import Theorems.hex_af.hex_9d.Thm_GlobalTheory_CompanionTheory_LatCHyp_dvd_of_witt_mem
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatCHyp
variable (l : ℕ) [Fact l.Prime]
namespace GlobalTheory.CompanionTheory.LatCHyp
theorem _root_.solution (k i : ℕ) (hi : i < k) (a : Ainf l) (b : Bk l k)
    (h : fk l k a * fk l k (xi0 l) ^ i = fk l k (xi0 l) ^ (i + 1) * b) : xi0 l ∣ a := by
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  apply dvd_of_witt_mem
  set w := wittToBDeRhamPlus (normInteger ℂ_[l]) l a with hw
  have h1 : Ideal.Quotient.mk (Ideal.span {tBdR l ^ k}) (w * xiB l ^ i) =
      Ideal.Quotient.mk _ (xiB l ^ (i + 1) * b) := by
    rw [map_mul, map_mul, map_pow, map_pow]
    exact h
  have h2 := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h1)
  have h3 : xiB l ^ (i + 1) ∣ tBdR l ^ k :=
    (pow_dvd_pow _ hi).trans (pow_dvd_pow_of_dvd (xi_dvd_fontaine_t l) k)
  have h4 : xiB l ^ (i + 1) ∣ w * xiB l ^ i := by
    obtain ⟨c, hc⟩ := h3.trans h2
    exact ⟨c + b, by linear_combination hc⟩
  rw [pow_succ', mul_comm w, mul_comm (xiB l)] at h4
  exact (mul_dvd_mul_iff_left (pow_ne_zero i (xiB_ne_zero l))).1 h4
end GlobalTheory.CompanionTheory.LatCHyp
