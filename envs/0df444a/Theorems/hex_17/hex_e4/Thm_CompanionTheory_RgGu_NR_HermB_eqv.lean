-- Prove2me | Theorems.hex_17.hex_e4.Thm_CompanionTheory_RgGu_NR_HermB_eqv
-- name    : CompanionTheory.RgGu.NR.HermB.eqv
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T20:51:36.795998+00:00
-- url     : https://prove2.me/theorems/17e4c5b5-6384-5935-aecd-9e03747d3a9d
-- title:
--   Herm B: eqv
-- statement:
--   The Herm B construction uses the eqv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ThetaContra.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/GeneralUnitaryRepresentations/ArchimedeanJacquetSegments/ThetaContra.lean#L37-L40

import Definitions.hex_fd.hex_c4.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_Complementary
import Definitions.hex_44.hex_10.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ProductTransposeInverseDualReverseImports
import Mathlib
import Definitions.hex_b0.hex_e5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_GelfandKazhdanContragredientImports
import Definitions.hex_b5.hex_65.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ContragredientProductIrreducibleImports
import Definitions.hex_63.hex_55.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_DualClassInvolutiveImports
import Definitions.hex_fe.hex_a8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_GlobalTheory_ParabolicInductionFiniteLength
import Definitions.hex_b8.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LanglandsSocleOfOrderFree
import Definitions.hex_9a.hex_ad.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_LocalLanglandsOfIrreducibleAdmissibleImports
import Definitions.hex_13.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DualClassTwistNegStatement
import Definitions.hex_34.hex_e5.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_BernsteinZelevinsky_TopAdm
import Definitions.hex_69.hex_c6.Def_CompanionTheory_RealGroups_GeneralUnitaryRepresentations_ArchimedeanJacquetSegments_ThetaContra
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.SplitWeil Zc Zc.Cos
open CompanionTheory CompanionTheory.RgGu CompanionTheory.RgGu.NR
open CompanionTheory.RgGu.NR.HermB
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem CompanionTheory.RgGu.NR.HermB.eqv {G V W : Type} [Group G] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) (g : G) (v : V) :
    e (ρ g v) = σ g (e v) := by sorry
