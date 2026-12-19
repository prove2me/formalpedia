-- Prove2me | Theorems.hex_18.hex_fa.Thm_UpperTheory_V_Cu2_TwistIne_emb_unique
-- name    : UpperTheory.V.Cu2.TwistIne.emb_unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T16:48:12.584507+00:00
-- url     : https://prove2.me/theorems/18faab28-3f9c-5634-bd59-2726749037f6
-- title:
--   Twist Ine: emb unique
-- statement:
--   The Twist Ine construction uses the emb unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FiniteOrderCongruences/PTwistIne.lean#L49-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/CuspidalTwists/FiniteOrderCongruences/PTwistIne.lean#L49-L150

import Definitions.hex_8c.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_TwistIne
import Definitions.hex_15.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_SelmerTransport_Places
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_de.hex_03.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__AbsPowOneNotIsAlgRat_164ae9f77981016f
import Definitions.hex_9b.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ConclusionAbsPow_62651d105448ad37
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_99.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PlaceEqOfContEmbCompEq
import Definitions.hex_38.hex_d9.Def_ReciprocityTheory_GaloisValuations_Global
import Definitions.hex_1c.hex_b7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_CuspidalTwists_FiniteOrderCongruences_PTwistIne
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_bd.hex_93.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hA
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_b5.hex_b7.Thm_GlobalTheory_TUniq_emb_unique
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.MainNotions.N IsLocalRing Polynomial
open UpperTheory.V.Base UpperTheory.V.Alg UpperTheory.V.HV UpperTheory.V.GradeZeroInterpolatingElement GlobalTheory.CuspRep GlobalTheory.HeckeGal GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Ws UpperTheory.V.Sd UpperTheory.V.Sd.S3
open UpperTheory.V.Cu
open scoped Matrix Pointwise
open UpperTheory UpperTheory.V UpperTheory.V.Cu2
open UpperTheory.V.Cu2.TwistIne

theorem UpperTheory.V.Cu2.TwistIne.emb_unique {Ω : Type} [Field Ω] [CharZero Ω] [IsAlgClosure ℚ Ω] {l : ℕ} [Fact l.Prime]
    (K' : IntermediateField ℚ Ω) [NumberField K'] (hdeg : Module.finrank ℚ K' = 2)
    (hsplit : ∀ A : ValuationSubring Ω, A.valuation (l : Ω) < 1 → Dec (F := ℚ) A ≤ K'.fixingSubgroup)
    (A : ValuationSubring Ω) (hA : A.valuation (l : Ω) < 1) (w : HeightOneSpectrum (𝓞 K'))
    (hw : Formalism.ConjugateSelfDual.IsPlaceOver A w) (j j' : w.adicCompletion K' →+* Qbar l) (hj : Continuous j) (hj' : Continuous j') :
    j = j' := by sorry
