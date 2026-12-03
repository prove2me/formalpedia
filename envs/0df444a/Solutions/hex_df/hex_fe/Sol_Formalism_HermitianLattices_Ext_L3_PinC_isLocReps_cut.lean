-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.PinC.isLocReps_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:11:04.032335+00:00
-- url     : https://prove2.me/submissions/633b09c4-015c-42d1-acd4-053835a3fa7b

import Definitions.hex_20.hex_b5.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_RepMassEqProdPsi
import Definitions.hex_f1.hex_8b.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsGlobalOfFibLocNeZero
import Definitions.hex_89.hex_88.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomLocFOfVdZero
import Definitions.hex_69.hex_72.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomMapOfEq
import Definitions.hex_54.hex_0f.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AbsNormSpanSingletonEq
import Definitions.hex_53.hex_a5.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LocFEqLocFAdjoinCut
import Theorems.hex_39.hex_7e.Thm_Formalism_HermitianLattices_Ext_L3_PinC_exists_isom_cut
import Theorems.hex_e9.hex_9d.Thm_Formalism_HermitianLattices_Ext_L3_PinC_fibLoc_cut
import Theorems.hex_40.hex_4e.Thm_Formalism_HermitianLattices_Ext_L3_GoodPrimeTerms_isIntegralAt_locF
import Theorems.hex_49.hex_57.Thm_Formalism_HermitianLattices_Ext_L3_LocF_locF_idem
import Theorems.hex_39.hex_66.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_cut_locF
import Theorems.hex_f7.hex_62.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_gmap_locF
import Theorems.hex_76.hex_e5.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_locF_idem
import Theorems.hex_bd.hex_b9.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsASD_cut
import Theorems.hex_6a.hex_d8.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsLatIn_cut
import Theorems.hex_ca.hex_06.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsSD_cut
import Theorems.hex_b8.hex_d7.Thm_Formalism_HermitianLattices_Ext_L3_UnimodularLocalization_exists_of_fibLoc_ne_zero
import Theorems.hex_c8.hex_8f.Thm_Formalism_HermitianLattices_Ext_L3_UnimodularLocalization_isIntegralLat_cut


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.Ext Formalism.HermitianLattices.Ext.L3 Formalism.HermitianLattices.Ext.L3.PinC
variable {K F V V' : Type} [Field K] [NumberField K] [StarRing K] [Field F] [NumberField F]
  [Algebra F K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
  [Module (𝓞 K) V'] [IsScalarTower (𝓞 K) K V']
variable {h : V →ₗ⋆[K] V →ₗ[K] K} {h' : V' →ₗ⋆[K] V' →ₗ[K] K}
namespace Formalism.HermitianLattices.Ext.L3.PinC
theorem _root_.solution (hK : Formalism.HermitianLatticesTheory.IsCMUnram K) (hF : IsFixF K F) (hs : h.IsSymm)
    (hd : IsTotPosDef h) (S : VecSplit h h') (h1 : h S.x₀ S.x₀ = 1) {L : Submodule (𝓞 K) V}
    (hL : Submodule.IsLattice K L) (hLi : Formalism.HermitianLatticesTheory.IsIntegralLat h L) (hx : S.x₀ ∈ L)
    {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal) (hv : vd h L 𝔭 ≤ 1) : IsLocReps S L 𝔭 {locF 𝔭 (S.cut L)} := by
  have hcLi := UnimodularLocalization.isIntegralLat_cut S hLi
  refine ⟨?_, ?_⟩
  · intro T hT
    rw [Finset.mem_singleton] at hT
    subst hT
    refine ⟨LocF.locF_idem 𝔭 _, GoodPrimeTerms.isIntegralAt_locF h𝔭.isPrime hF hcLi, ?_⟩
    rw [fibLoc_cut hK hF hs hd S h1 hL hLi hx h𝔭 hv]
    exact one_ne_zero
  · intro T hT _ hf
    refine ⟨locF 𝔭 (S.cut L), ⟨Finset.mem_singleton_self _, ?_⟩, ?_⟩
    · obtain ⟨g, hg, hgx, hgT⟩ := UnimodularLocalization.exists_of_fibLoc_ne_zero S hf
      rw [← LocalizedFibreSets.gmap_locF] at hgx
      obtain ⟨g', hg', he, -⟩ := exists_isom_cut hK hF hs hd S h1 hL hLi hx h𝔭 hv hg hgx
      refine ⟨g', hg', ?_⟩
      rw [he, LocalizedFibreSets.gmap_locF, LocalizedFibreSets.cut_locF, hgT, hT]
    · rintro T₀ ⟨hT₀, -⟩
      exact Finset.mem_singleton.mp hT₀
end Formalism.HermitianLattices.Ext.L3.PinC
