-- Prove2me | solution 1 for GlobalTheory.ColPeriod.valuation_PtilE_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T02:44:56.678604+00:00
-- url     : https://prove2.me/submissions/046561d6-3035-4347-9a13-d117e972922a

import Mathlib
import Definitions.hex_7e.hex_71.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_BadPrimesPeriodBound
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_InterlacingEquivariance
import Definitions.hex_b1.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsMulAddEqOneOfNotMem
import Definitions.hex_88.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TransportedWeylLatticeHermitianDuality
import Definitions.hex_38.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ActPMemLocPDelStdOfIsBasisAt
import Definitions.hex_20.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NotDvdCardOfInjective
import Theorems.hex_bb.hex_f5.Thm_GlobalTheory_ColPeriod_not_dvd_card_stab_form
import Theorems.hex_e2.hex_d8.Thm_GlobalTheory_ColPeriod_valuation_pair_br_le_one
import Theorems.hex_08.hex_f7.Thm_GlobalTheory_ColPeriod_mem_divs
import Theorems.hex_65.hex_c8.Thm_GlobalTheory_ColPeriod_natCast_notMem_of_ne
import Theorems.hex_6f.hex_8a.Thm_GlobalTheory_ColPeriod_T_mem_of_piT_mem
import Theorems.hex_13.hex_9b.Thm_GlobalTheory_ColPeriod_piT_notMem_rowSG
import Theorems.hex_87.hex_7c.Thm_GlobalTheory_ColPeriod_valuation_inv_natCast
import Theorems.hex_95.hex_47.Thm_GlobalTheory_ColPeriod_wt_eq_card
import Theorems.hex_38.hex_4e.Thm_P2M_GlobalTheory_ColPeriod_csOf_apply__a0ff0b31d2a8
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_e2.hex_97.Thm_Formalism_L2_Col_mem_divs


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ColPeriod
open NumberField IsDedekindDomain Formalism.L2.Col Formalism.HermitianLatticesTheory Formalism.BasicNotions Formalism.L2.DIV Polynomial
open scoped Matrix
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
namespace GlobalTheory.ColPeriod
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (hsel : IsSel X sel) (u : Pr.Word) (hS : Pr.T u ∈ S)
    (hB : Br.BrIntegral X.K (N_m_succ R) (W.lamTrue u R.m) W.sgTrue)
    (hI : ∀ τ, Br.Interlace (N_m_succ R) (W.lamTrue u R.m τ) (W.sgTrue τ))
    (hSh : ∀ τ, Br.SameShift (W.lamTrue u R.m τ) (W.sgTrue τ))
    (P : LevFam X.E X.K R.r Pr.vGs) (hP : (mtildeGSD W Ch sel mu P).Ok) {p : ℕ} (hp : p.Prime) (hpT : Pr.T u ≠ p)
    (hb : 2 * X.f * R.N R.m + 1 < p) (w : HeightOneSpectrum (𝓞 X.K)) (hw : ((p : ℕ) : 𝓞 X.K) ∈ w.asIdeal)
    (ψ : (evGSD W Ch sel mu P u).EqFun) (hψ : ∀ d, ψ.1 d ∈ localization₂ w.asIdeal ((evGSD W Ch sel mu P u).Del d))
    (F : MtildeV W Ch sel mu P) (hF : F ∈ MtildeL W Ch sel mu P) :
    w.valuation X.K (PtilE W Ch sel mu P hP u ψ F) ≤ 1 := by
  let _ := hP.fintypeCl
  have e : PtilE W Ch sel mu P hP u ψ F = ∑ c : (mtildeGSD W Ch sel mu P).Cl,
      ((((mtildeGSD W Ch sel mu P).toCSDOf hP (mtildeGSD W Ch sel mu P).outSec).wt c : X.K))⁻¹ *
        pairBK W.sgTrue (brC W u (ψ.1 ((mtildeGSD W Ch sel mu P).outSec.rep c)))
          (F.1 ((mtildeGSD W Ch sel mu P).outSec.rep c)) :=
    csOf_apply₂ hP (mtildeGSD W Ch sel mu P).outSec _ ψ.1 F.1
  rw [e]
  refine Valuation.map_sum_le _ fun c _ => ?_
  have hE : Module.finrank ℚ X.E = 2 * X.f := by
    rw [← Module.finrank_mul_finrank ℚ X.F X.E, hX.rankE, ← hX.card_Tau, mul_comm]
    rfl
  haveI := hP.fin_stab ((mtildeGSD W Ch sel mu P).outSec.rep c)
  have h1 := not_dvd_card_stab_form (rowTy Ch sel mu P).inv ((mtildeGSD W Ch sel mu P).outSec.rep c) hp
    (lt_of_le_of_lt (by rw [hE]; gcongr; omega) hb)
  rw [map_mul, valuation_inv_natCast w hp hw (by rw [wt_eq_card]; exact h1), one_mul]
  refine valuation_pair_br_le_one (N_m_succ R) _ _ hB hI hSh (ST := Pr.vT u) (pi := Pr.piT u) (fun Q hQ => ?_)
    (piT_notMem_rowSG sel mu hPr hsel u hS) (p := p) (fun Q hQ h => ?_) w hw _ (fun τ => ?_) _ (hψ _) (hF _)
  · obtain ⟨a, b, hab⟩ := hPr.piT_cop u
    exact Q.1.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (hab ▸ Q.1.asIdeal.add_mem (Q.1.asIdeal.mul_mem_left _ (mem_divs Q.2)) (Q.1.asIdeal.mul_mem_left _ hQ)))
  · exact natCast_notMem_of_ne (hPr.T_prime u) hp hpT Q h (T_mem_of_piT_mem hPr u (mem_divs hQ))
  · have h2 : RingOfIntegers.mapRingHom (X.emb τ) (X.conjO (Pr.piT u)) ∉ w.asIdeal := by
      intro h
      refine natCast_notMem_of_ne (hPr.T_prime u) hp hpT w hw ?_
      have h3 := congrArg (RingOfIntegers.mapRingHom (X.emb τ)) (hPr.piT_norm u)
      rw [map_mul, map_natCast] at h3
      rw [← h3]
      exact w.asIdeal.mul_mem_left _ h
    exact (w.valuation_eq_one_iff_notMem (K := X.K)).2 h2
end GlobalTheory.ColPeriod
