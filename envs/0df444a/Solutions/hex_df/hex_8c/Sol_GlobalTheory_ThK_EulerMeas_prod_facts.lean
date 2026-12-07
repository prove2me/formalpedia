-- Prove2me | solution 1 for GlobalTheory.ThK.EulerMeas.prod_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T19:44:08.468886+00:00
-- url     : https://prove2.me/submissions/9d0bb998-8fc1-47f1-af37-44e1be3ef0fc

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_a2.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsFinsetOfEventually
import Definitions.hex_95.hex_f5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LintegralFintypeProdEqProd
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_10.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaStabilizerExists
import Definitions.hex_5c.hex_d2.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsUniqueIsProdMeasureFinAway
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompFinMemIntLocAdele
import Definitions.hex_2a.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitIdelesOpenStatement
import Definitions.hex_cb.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesCompactOfLocalBoundsStatement
import Definitions.hex_91.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompMemOfIsStab
import Definitions.hex_62.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitAtUnitArch
import Definitions.hex_3c.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousComponents
import Definitions.hex_d4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtUnitArchOfMemIdelesAt
import Definitions.hex_ff.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvIOneSubEInf
import Definitions.hex_a9.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HaarStabilizerNormalizedLocalProduct
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler
open GlobalTheory.Doubling (absE absEv unitFin ideleAt)
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.EulerMeas
namespace GlobalTheory.ThK.EulerMeas
theorem _root_.solution {G H : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [Group H] [TopologicalSpace H]
    [MeasurableSpace H]
    (hG : IsTopologicalGroup G ∧ LocallyCompactSpace G ∧ SecondCountableTopology G ∧ T2Space G ∧ BorelSpace G)
    (hH : IsTopologicalGroup H ∧ LocallyCompactSpace H ∧ SecondCountableTopology H ∧ T2Space H ∧ BorelSpace H)
    (μ : Measure G) (ν : Measure H) (hμ : μ.IsHaarMeasure) (hν : ν.IsHaarMeasure) :
    (IsTopologicalGroup (G × H) ∧ LocallyCompactSpace (G × H) ∧ SecondCountableTopology (G × H) ∧ T2Space (G × H) ∧
      BorelSpace (G × H)) ∧ (μ.prod ν).IsHaarMeasure ∧ (SigmaFinite μ ∧ SFinite μ) ∧ SigmaFinite ν ∧ SFinite ν := by
  obtain ⟨_, _, _, _, _⟩ := hG
  obtain ⟨_, _, _, _, _⟩ := hH
  exact ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩, inferInstance,
    ⟨inferInstance, inferInstance⟩, inferInstance, inferInstance⟩
end GlobalTheory.ThK.EulerMeas
