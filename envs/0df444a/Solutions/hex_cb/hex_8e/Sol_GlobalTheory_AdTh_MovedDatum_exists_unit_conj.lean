-- Prove2me | solution 1 for GlobalTheory.AdTh.MovedDatum.exists_unit_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T14:18:16.973141+00:00
-- url     : https://prove2.me/submissions/2b6a57b1-8729-48bf-8f1f-7f2ad4256388

import Mathlib
import Definitions.hex_53.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignFirstStatement
import Definitions.hex_61.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaPairCharactersAtLevelStatement
import Definitions.hex_6b.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelPointSmulIntegralOfFourierCoeffNeZeroStatement
import Definitions.hex_9b.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneSubIdempotentSmulMemLatticeStatement
import Definitions.hex_8e.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdempotentSumConjSumOrthogonalDvdStatement
import Definitions.hex_94.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdelicMatrixMemLatticeOfColumnsStatement
import Definitions.hex_85.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSelfDualCHLat
import Definitions.hex_bb.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenMapTranspose
import Definitions.hex_c4.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinPartConjMem
import Definitions.hex_af.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SelfDualLatticePairingDual
import Definitions.hex_73.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_IsSelfDualCLatFrame
import Definitions.hex_48.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_SmulMemLatO
import Definitions.hex_d7.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdempotentMulEqZeroOfOrthogonal
import Definitions.hex_b3.hex_06.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenReads
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_a3.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeIsometrySignSecond
import Theorems.hex_c1.hex_b3.Thm_GlobalTheory_AdTh_MovedDatum_idem_div_mem
import Theorems.hex_c9.hex_64.Thm_Formalism_DivisionValues_exponent_index_lattice_hstar
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_83.hex_3e.Thm_Formalism_MainNotions_G_IsCs_three_le
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_35.hex_3d.Thm_GlobalTheory_DoubleCosetAdjoint_Rel_symm
import Theorems.hex_a1.hex_99.Thm_GlobalTheory_MovedIdem_finPart_conj_mem
import Theorems.hex_1f.hex_7d.Thm_GlobalTheory_SelfDualGenus_one_notMem
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Complex MeasureTheory IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.AdTh GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level Host
open GlobalTheory.SW hiding Level IsSB
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.IndefR.FWT Formalism.L2.Pj
open scoped TensorProduct Classical ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory GlobalTheory.AdTh GlobalTheory.AdTh.MovedDatum
variable {D : D7}
namespace GlobalTheory.AdTh.MovedDatum
theorem _root_.solution {H : Geo.Tor.Host D.host.E} (l : Geo.Tor.Level H) {e : AE D}
    {P : Finset (Formalism.L2.DIV.Pl D.host.E)} (he : IsIdemSum e P) (hP : ∀ PP ∈ P, l.Mb ≤ PP.asIdeal) (j : ℕ) :
    ∃ s ∈ l.Mb ^ (j + 1), (s : D.host.E) ≠ 0 ∧ finPart D (cA D e * incA D (s : D.host.E)⁻¹) ∈ intAE D := by
  have hco : IsCoprime (l.Mb ^ (j + 1)) (Mfr l) := (Ideal.isCoprime_iff_sup_eq.2 l.coprime).pow_left
  obtain ⟨x, hx, y, hy, hxy⟩ := Ideal.isCoprime_iff_exists.1 hco
  have hstar : ∀ a : 𝓞 D.host.E, ((H.bar a : 𝓞 D.host.E) : D.host.E) = star (a : D.host.E) := fun a => H.bar_eq a
  have hbb : ∀ a : 𝓞 D.host.E, H.bar (H.bar a) = a := fun a =>
    RingOfIntegers.coe_injective (by
      change ((H.bar (H.bar a) : 𝓞 D.host.E) : D.host.E) = (a : D.host.E)
      rw [hstar, hstar, star_star])
  have hy' : H.bar y ∈ l.Mb := by
    obtain ⟨m, hm, rfl⟩ := (Ideal.mem_map_iff_of_surjective (H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) H.bar.surjective).1 hy
    change H.bar (H.bar m) ∈ _
    rwa [hbb]
  have hM : (l.M : 𝓞 D.host.E) ∈ l.Mb * Mfr l := by
    rw [show l.Mb * Mfr l = _ from l.prod]; exact Ideal.mem_span_singleton_self _
  by_cases h0 : x = 0
  · refine ⟨l.M ^ (j + 1), Ideal.pow_mem_pow (Ideal.mul_le_left hM) _, ?_, ?_⟩
    · have : l.M ≠ 0 := by have := l.three_le; omega
      exact_mod_cast pow_ne_zero _ this
    · have hP0 : ∀ PP, PP ∉ P := fun PP hPP => by
        rw [h0, zero_add] at hxy
        rw [hxy, map_one] at hy'
        exact PP.isPrime.one_notMem (hP PP hPP hy')
      obtain ⟨⟨es, -, rfl⟩, -⟩ := he
      rw [Finset.sum_eq_zero fun PP hPP => absurd hPP (hP0 PP), RingHom.map_zero, zero_mul, RingHom.map_zero]
      exact zero_mem _
  refine ⟨x, hx, fun h => h0 (RingOfIntegers.coe_injective (h.trans (map_zero _).symm)), ?_⟩
  have := GlobalTheory.MovedIdem.finPart_conj_mem (idem_div_mem he (H.bar x) fun PP hPP hm => by
    have := add_mem hm (hP PP hPP hy')
    rw [← map_add, hxy, map_one] at this
    exact PP.isPrime.one_notMem this)
  rwa [hstar, star_inv₀, star_star] at this
end GlobalTheory.AdTh.MovedDatum
