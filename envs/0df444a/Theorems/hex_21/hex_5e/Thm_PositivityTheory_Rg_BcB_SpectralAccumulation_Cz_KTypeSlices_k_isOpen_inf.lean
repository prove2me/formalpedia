-- Prove2me | Theorems.hex_21.hex_5e.Thm_PositivityTheory_Rg_BcB_SpectralAccumulation_Cz_KTypeSlices_k_isOpen_inf
-- name    : PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices.k_isOpen_inf
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:59:59.009484+00:00
-- url     : https://prove2.me/theorems/215e89a4-3911-53be-9a3c-179b98802418
-- title:
--   KType Slices: k is Open inf
-- statement:
--   The KType Slices construction uses the k is Open inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PTypesK.lean#L50-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/InfinitesimalCharacterLimits/LieSumDecompositions/PTypesK.lean#L50-L52

import Definitions.hex_a7.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypesT
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_f9.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementB
import Definitions.hex_93.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermAuxiliaryStatementA
import Definitions.hex_24.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_LieSumDecompositions_PTypesK
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.SpectralAccumulation PositivityTheory.Rg.BcB.SpectralAccumulation.Cz PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
omit [Field E] [NumberField E] [IsCMField E]

theorem PositivityTheory.Rg.BcB.SpectralAccumulation.Cz.KTypeSlices.k_isOpen_inf {G : Type} [Group G] [TopologicalSpace G] {H H' : Subgroup G} (h : IsOpen (H : Set G))
    (h' : IsOpen (H' : Set G)) : IsOpen ((H ⊓ H' : Subgroup G) : Set G) := by sorry
