-- Prove2me | solution 1 for Formalism.L2.Col.piT_dvd_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T06:59:22.646585+00:00
-- url     : https://prove2.me/submissions/76f79f7a-cb33-4238-91de-3d9392b6099d

import Mathlib
import Definitions.hex_17.hex_dc.Def_Formalism_LocalToGlobal_Columns_StdLatUnimodular
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_ef.hex_cf.Def_Formalism_HermitianLattices_FinalNeighbourConstruct
import Definitions.hex_3f.hex_f5.Def_Formalism_SatakeDualWeyl_KpqSubgroupCompact
import Definitions.hex_10.hex_24.Def_Formalism_LocalToGlobal_Columns_DecoFin
import Theorems.hex_d1.hex_e4.Thm_Formalism_L2_Col_decoFin_mem_of_mem_divs
import Theorems.hex_a5.hex_85.Thm_Formalism_L2_Col_Primes_Ok_absNorm_piT
import Theorems.hex_7f.hex_fe.Thm_Formalism_UG_Final_KpqSubgroupCompact


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.HermitianLatticesTheory
variable {X : Fields} {Pr : Primes X}
namespace Formalism.L2.Col
theorem _root_.solution (hX : X.Ok) (hPr : Pr.Ok) (u : Pr.Word) (r : 𝓞 X.E)
    (hr : ∀ P : Pr.vT u, r ∈ P.1.asIdeal) : Pr.piT u ∣ r := by
  classical
  have hbase : (↑(Pr.vT u) : Set (HeightOneSpectrum (𝓞 X.E))).Pairwise
      (Function.onFun IsCoprime fun Q => Q.asIdeal) := by
    intro Q _ Q' _ hne
    change IsCoprime Q.asIdeal Q'.asIdeal
    rw [Ideal.isCoprime_iff_sup_eq]
    exact Ideal.IsMaximal.coprime_of_ne Q.isMaximal Q'.isMaximal
      fun h => hne (HeightOneSpectrum.ext h)
  have h1 : ∏ Q ∈ Pr.vT u, Q.asIdeal ∣ Ideal.span {Pr.piT u} :=
    Finset.prod_dvd_of_coprime hbase fun Q hQ => by
      rw [Ideal.dvd_span_singleton]
      exact decoFin_mem_of_mem_divs hQ
  have h2 : ∏ Q ∈ Pr.vT u, Q.asIdeal ∣ Ideal.span {r} :=
    Finset.prod_dvd_of_coprime hbase fun Q hQ => by
      rw [Ideal.dvd_span_singleton]
      exact hr ⟨Q, hQ⟩
  have hN : Ideal.absNorm (∏ Q ∈ Pr.vT u, Q.asIdeal) = Pr.T u ^ X.f := by
    rw [map_prod, Finset.prod_congr rfl fun Q hQ => hPr.vT_norm u Q hQ, Finset.prod_const,
      hPr.vT_card]
  obtain ⟨J, hJ⟩ := h1
  have hJ1 : Ideal.absNorm J = 1 := by
    have := congrArg Ideal.absNorm hJ
    rw [map_mul, hN, hPr.absNorm_piT hX u] at this
    exact (Nat.eq_of_mul_eq_mul_left (pow_pos (hPr.T_prime u).pos _) (by rw [mul_one]; exact this)).symm
  rw [Ideal.absNorm_eq_one_iff.1 hJ1, Ideal.mul_top] at hJ
  rw [← hJ] at h2
  rw [Ideal.dvd_span_singleton, Ideal.mem_span_singleton] at h2
  exact h2
end Formalism.L2.Col
