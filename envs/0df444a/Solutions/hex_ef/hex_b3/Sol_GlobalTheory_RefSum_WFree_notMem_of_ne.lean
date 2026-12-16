-- Prove2me | solution 1 for GlobalTheory.RefSum.WFree.notMem_of_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:49:35.782168+00:00
-- url     : https://prove2.me/submissions/5fc80401-270a-489d-8074-cc75e71f8875

import Mathlib
import Definitions.hex_4d.hex_14.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EightDvdNCol
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_97.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MulSmulIdemMem
import Definitions.hex_68.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_Divisors_WedgeNrmLeOfWedgeNormLe
import Definitions.hex_2c.hex_c7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CongModRefl
import Definitions.hex_8b.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasUnramifiedIntegralFramedPointsOfGoodPlacesStatement
import Definitions.hex_92.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplexUniformizationLawsOfGoodDeepCoverStatement
import Definitions.hex_13.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTwSecOfConst
import Definitions.hex_77.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMulInvPow
import Definitions.hex_19.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdConjDifferentAndSum
import Definitions.hex_cf.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsKeySectionInverseRootTwistingSectionSpreadStatement
import Definitions.hex_9a.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseLocusExponentTwistingSectionMulLeStatement
import Definitions.hex_67.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNumberFieldPoint
import Definitions.hex_fe.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsExtraSide
import Definitions.hex_97.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReferenceExponentPrimeBound
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_8e.hex_57.Thm_Formalism_NG_IdemLiftAlt_mul_mem_left
import Theorems.hex_3a.hex_de.Thm_GlobalTheory_ThetaCone_isPrime
import Theorems.hex_a8.hex_6e.Thm_GlobalTheory_WeightFamily_Reading_Isometric_cast
import Theorems.hex_1b.hex_8f.Thm_ReciprocityTheory_ChartRestriction_G_FD_MajorantOperators_add_mem
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatTw GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.RefSum GlobalTheory.RefSum.WFree
namespace GlobalTheory.RefSum.WFree
theorem _root_.solution {K : Type} [Field K] [NumberField K] (w : HeightOneSpectrum (𝓞 K)) {p q : ℕ} (hp : p.Prime)
    (hq : q.Prime) (hne : p ≠ q) (h : ((q : ℕ) : 𝓞 K) ∈ w.asIdeal) : ((p : ℕ) : 𝓞 K) ∉ w.asIdeal := fun h' => by
  have hc : IsCoprime ((p : ℕ) : 𝓞 K) ((q : ℕ) : 𝓞 K) := ((Nat.coprime_primes hp hq).2 hne).cast
  obtain ⟨a, b, e⟩ := hc
  exact w.isPrime.ne_top ((Ideal.eq_top_iff_one _).2 (e ▸ add_mem (Ideal.mul_mem_left _ _ h') (Ideal.mul_mem_left _ _ h)))
end GlobalTheory.RefSum.WFree
