-- Prove2me | Theorems.hex_21.hex_fc.Thm_GlobalTheory_CompanionTheory_LimV_BlockTy_type_transfer
-- name    : GlobalTheory.CompanionTheory.LimV.BlockTy.type_transfer
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T18:43:03.693947+00:00
-- url     : https://prove2.me/theorems/21fcdb66-4ff1-504b-9874-acac83f6452f
-- title:
--   Block Ty: type transfer
-- statement:
--   The Block Ty construction uses the type transfer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LimitBlockTypes.lean#L139-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LimitBlockTypes.lean#L139-L147

import Mathlib
import Definitions.hex_28.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_TwistStripLimits_BlockTypes
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_87.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlatAbsoluteCharacter
import Definitions.hex_02.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TypedSecondBlockRestriction
import Definitions.hex_b8.hex_ab.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CommuteRtOfMemZalg
import Definitions.hex_71.hex_6d.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PProjA
import Definitions.hex_a1.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LimitBlockTypes
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LimV GlobalTheory.CompanionTheory.LimV.BlockTy
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {N r s : ℕ}

theorem GlobalTheory.CompanionTheory.LimV.BlockTy.type_transfer {W : Submodule ℂ (Kinf E N → ℂ)} [FiniteDimensional ℂ W] {φ : Sm E N}
    (hφ : ∀ g, (fun k : Kinf E N => φ.1 (g * infGL E N (Unitary.toUnits k))) ∈ W) (f : Sm E N →ₗ[ℂ] Sm E N)
    (hf : ∀ k : Kinf E N, f (act (.cpt k) φ) = act (.cpt k) (f φ)) (g : GA E N) :
    (fun k : Kinf E N => (f φ).1 (g * infGL E N (Unitary.toUnits k))) ∈ W := by sorry
