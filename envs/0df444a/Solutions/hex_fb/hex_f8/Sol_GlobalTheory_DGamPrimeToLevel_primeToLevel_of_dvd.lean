-- Prove2me | solution 1 for GlobalTheory.DGamPrimeToLevel.primeToLevel_of_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T07:19:32.096641+00:00
-- url     : https://prove2.me/submissions/d5f49566-ad23-4891-95a4-5a64d224c9dd

import Mathlib
import Definitions.hex_2f.hex_7b.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LatticeAutomorphismLcm
import Definitions.hex_82.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DGamCoprime
import Definitions.hex_a3.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PrimeLeSuccOfDvdMinkM
import Definitions.hex_dc.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIntSmulMem
import Definitions.hex_10.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CardDvdSumTracePow
import Definitions.hex_5a.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimesLargeOfSizesUsed
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
import Theorems.hex_87.hex_fd.Thm_GlobalTheory_prime_le_succ_of_dvd_minkM
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DGamPrimeToLevel
open Formalism.BasicNotions Formalism.MainNotions NumberField GlobalTheory.IndefiniteRowSideFullHecke.LatticeAutomorphismLcm
namespace GlobalTheory.DGamPrimeToLevel
theorem _root_.solution {D : D7} (h : PrimesLarge D) {n : ℕ} (hn : n ∣ minkM (minkRank D)) :
    PrimeToLevel D n := by
  have hp : ∀ p : ℕ, p.Prime → p ∣ n → p ≤ minkRank D + 1 := fun p hp hpn =>
    GlobalTheory.prime_le_succ_of_dvd_minkM _ p hp (hpn.trans hn)
  have key : ∀ p : ℕ, p.Prime → minkRank D + 1 < p → Nat.Coprime n p := by
    intro p hpp hlt
    refine ((Nat.Prime.coprime_iff_not_dvd hpp).2 fun h => ?_).symm
    have := hp p hpp h
    omega
  obtain ⟨g1, g2, g3, g4⟩ := h
  exact ⟨hn, hp, key _ D.host.hyp.1 g3, key _ D.host.hyp.2.1 g4,
    fun a => key _ (D.host.g_prime a) (g2 a), fun u => key _ (D.mem u).A.T_prime (g1 u)⟩
end GlobalTheory.DGamPrimeToLevel
