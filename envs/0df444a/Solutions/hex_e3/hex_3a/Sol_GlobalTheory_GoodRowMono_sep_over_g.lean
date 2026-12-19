-- Prove2me | solution 1 for GlobalTheory.GoodRowMono.sep_over_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T13:45:51.263483+00:00
-- url     : https://prove2.me/submissions/3d082757-7e83-4318-a56a-7fe279162dc1

import Definitions.hex_b4.hex_3e.Def_Development_DiscreteGroups_GlobalIrreducibility_DzBigDef
import Definitions.hex_e3.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_IsPotCrysAtOfMono0
import Definitions.hex_e5.hex_aa.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_StringRepresentations_FrobDualOfTripleAttN
import Definitions.hex_98.hex_59.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RankOneCuspidalUnitaryCharEquivApplySymm
import Definitions.hex_e2.hex_20.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MonodromyTrivialEverywhere
import Definitions.hex_4d.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ConjOfFrobeniusMatch
import Definitions.hex_3b.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GeneralAdmissibleOfIrreducibilityStmt
import Definitions.hex_9f.hex_5d.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_TypeConditions_Triple
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_e4.hex_32.Thm_GlobalTheory_GoodRowMono_separable_fixed
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_82.hex_1c.Thm_GlobalTheory_TypePlaceCover_place_cover


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal NumberField IsDedekindDomain Polynomial Formalism.L2.Host GlobalTheory.Pst GlobalTheory.GalOfCusp GlobalTheory.TripleLocal GlobalTheory.TypeLeaf
open GlobalTheory GlobalTheory.GoodRowMono
variable {D : D7}
namespace GlobalTheory.GoodRowMono
theorem _root_.solution {T : GlobalTheory.RowTie.WDTie D.nd D.naut} (hG : UpperTheory.GalS.GalHodgeN D T)
    {σ : D.what₂.FT} {π : D.naut.CG D.R.r} (hg : D.nd.goodRow σ) (hc : D.naut.csd π)
    (hlab : ∀ k v, D.nd.lab k σ v = D.naut.items₂ k (D.naut.plGw k v) (D.naut.locG π (D.naut.plGw k v)))
    (k : Fin 2) {w : PlE D.host} (hk : w ∈ placesOver D.host.E (D.host.g k)) :
    UpperTheory.GalS.Sep D.nd D.naut (D.naut.locG π w) := by
  have h0 : ∀ v, UpperTheory.GalS.Sep D.nd D.naut (D.naut.locG π (D.naut.plGw k v)) := fun v =>
    ⟨fun u hu hw => hG.2.1 k v _ (by rw [← hlab, (D.nd.lab_monic k σ v).2, D.naut.locG_dim]) u hu hw,
      _, D.ntypes.tg_mem k v, separable_fixed hg hlab k v⟩
  obtain ⟨v, rfl | hv⟩ := GlobalTheory.TypePlaceCover.place_cover D k w hk
  · exact h0 v
  · exact hG.2.2.1 π hc _ _ hv (h0 v)
end GlobalTheory.GoodRowMono
