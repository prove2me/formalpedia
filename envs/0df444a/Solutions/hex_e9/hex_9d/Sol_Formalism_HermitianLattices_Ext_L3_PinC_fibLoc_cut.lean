-- Prove2me | solution 1 for Formalism.HermitianLattices.Ext.L3.PinC.fibLoc_cut
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T06:50:45.724299+00:00
-- url     : https://prove2.me/submissions/88e47435-455a-4a57-9e4b-1e09e8f60169

import Definitions.hex_20.hex_b5.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_RepMassEqProdPsi
import Definitions.hex_f1.hex_8b.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsGlobalOfFibLocNeZero
import Definitions.hex_89.hex_88.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomLocFOfVdZero
import Definitions.hex_69.hex_72.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_ExistsIsomMapOfEq
import Definitions.hex_54.hex_0f.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_AbsNormSpanSingletonEq
import Definitions.hex_53.hex_a5.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_UnimodularClassRepresentatives_LocFEqLocFAdjoinCut
import Theorems.hex_c5.hex_64.Thm_Formalism_HermitianLattices_Ext_L3_PinC_locF_adjoin_congr
import Theorems.hex_7a.hex_1c.Thm_Formalism_HermitianLattices_Ext_L3_PinC_locF_eq_locF_adjoin_cut
import Theorems.hex_bb.hex_85.Thm_Formalism_HermitianLattices_Ext_L3_LocF_le_locF
import Theorems.hex_49.hex_57.Thm_Formalism_HermitianLattices_Ext_L3_LocF_locF_idem
import Theorems.hex_39.hex_66.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_cut_locF
import Theorems.hex_f7.hex_62.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_gmap_locF
import Theorems.hex_b2.hex_a0.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_le_locF
import Theorems.hex_76.hex_e5.Thm_Formalism_HermitianLattices_Ext_L3_LocalizedFibreSets_locF_idem
import Theorems.hex_bd.hex_b9.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsASD_cut
import Theorems.hex_6a.hex_d8.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsLatIn_cut
import Theorems.hex_ca.hex_06.Thm_Formalism_HermitianLattices_Ext_L3_U0_IsSD_cut
import Theorems.hex_e4.hex_e3.Thm_Formalism_HermitianLattices_Ext_L3_UnimodularLocalization_isIntegralLat_gmap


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
    {𝔭 : Ideal (𝓞 F)} (h𝔭 : 𝔭.IsMaximal) (hv : vd h L 𝔭 ≤ 1) : fibLoc S L 𝔭 (locF 𝔭 (S.cut L)) = 1 := by
  have hxL : S.x₀ ∈ locF 𝔭 L := LocF.le_locF 𝔭 L hx
  rw [fibLoc, Nat.card_eq_one_iff_exists]
  refine ⟨⟨locF 𝔭 L, LocF.locF_idem 𝔭 L, ⟨1, one_mem _, autSub_gmap_one _⟩, hxL,
    by rw [LocalizedFibreSets.cut_locF, LocF.locF_idem]⟩, ?_⟩
  rintro ⟨Λ, -, ⟨g, hg, rfl⟩, hΛx, hΛc⟩
  apply Subtype.ext
  show Formalism.HermitianLatticesTheory.gmap g (locF 𝔭 L) = locF 𝔭 L
  have hMi := UnimodularLocalization.isIntegralLat_gmap hg hLi
  rw [LocalizedFibreSets.gmap_locF] at hΛx hΛc ⊢
  rw [locF_eq_locF_adjoin_cut hK hF S h1 hMi h𝔭 hΛx,
    locF_eq_locF_adjoin_cut hK hF S h1 hLi h𝔭 hxL]
  apply locF_adjoin_congr hK hF S h𝔭
  rw [← LocalizedFibreSets.cut_locF, hΛc, LocF.locF_idem]
end Formalism.HermitianLattices.Ext.L3.PinC
