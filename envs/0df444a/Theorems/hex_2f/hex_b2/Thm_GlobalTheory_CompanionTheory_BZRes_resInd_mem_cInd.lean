-- Prove2me | Theorems.hex_2f.hex_b2.Thm_GlobalTheory_CompanionTheory_BZRes_resInd_mem_cInd
-- name    : GlobalTheory.CompanionTheory.BZRes.resInd_mem_cInd
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:51:45.223997+00:00
-- url     : https://prove2.me/theorems/2fb27d5e-0005-5ae9-a3d2-5061578eb79d
-- title:
--   BZRes: res Ind mem c Ind
-- statement:
--   The BZRes construction uses the res Ind mem c Ind property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResidueSequenceHolds.lean#L100-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ResidueSequenceHolds.lean#L100-L125

import Mathlib
import Definitions.hex_a7.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_GenericUnitaryGL_LeibnizOrders_LeibnizOrd
import Definitions.hex_c7.hex_39.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EGPgTrueEqLastIff
import Definitions.hex_98.hex_6f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SectionConstructedFromDoubleCosetStatement
import Definitions.hex_a4.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InducedFunctionFromCompactDataStatement
import Definitions.hex_6c.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactTransversalDoubleCosetStatement
import Definitions.hex_7c.hex_14.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportInducedFunctionClosedStatement
import Definitions.hex_29.hex_ee.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SurjectiveIntertwinerQuotientEquivStatement
import Definitions.hex_e7.hex_11.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BijectiveIntertwinerSubrepEquivStatement
import Definitions.hex_8c.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedDoubleCosetCriterionStatement
import Definitions.hex_85.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenDoubleCosetCriterionStatement
import Definitions.hex_d1.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionClosedCellStatement
import Definitions.hex_f4.hex_12.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalSectionOpenCellStatement
import Definitions.hex_49.hex_9c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicClosedStatement
import Definitions.hex_bf.hex_2e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemHPGIffConjugateParabolicStatement
import Definitions.hex_cc.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ClosedCellInducingCharacterStatement
import Definitions.hex_c0.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OpenCellInducingCharacterStatement
import Definitions.hex_46.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothParabolicInductionProductStatement
import Definitions.hex_2b.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ResidueSequenceHolds
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib GlobalTheory.RgGu.Leib Topology
open scoped TensorProduct
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZRes
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {W₀ W₁ W₂ : Type} [AddCommGroup W₀] [Module ℂ W₀] [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]

theorem GlobalTheory.CompanionTheory.BZRes.resInd_mem_cInd {Q P : Subgroup G} {x : G} (hLS : LocSec Q P x) (hP : IsClosed (P : Set G))
    (B₀ : Set G) (hB : IsCompact B₀) (hB1 : B₀ ∈ 𝓝 (1 : G))
    (K₀ : Set G) (hK₀ : IsCompact K₀) (hIw : ∀ g : G, ∃ q ∈ Q, ∃ c ∈ K₀, g = q * c)
    (σ : Representation ℂ Q W₁) (H : Subgroup P)
    (hH : ∀ p : P, p ∈ H ↔ x * (p : G) * x⁻¹ ∈ Q) (τ : Representation ℂ H W₂) (E : W₁ ≃ₗ[ℂ] W₂)
    (hE : ∀ (h : H) (hq : x * ((h : P) : G) * x⁻¹ ∈ Q) (v : W₁), τ h (E v) = E (σ ⟨_, hq⟩ v))
    (f : smoothPart (ind Q σ)) (T : Set G) (hT : IsClosed T) (hTs : T ⊆ dcos Q P x)
    (hTQ : ∀ q ∈ Q, ∀ g ∈ T, q * g ∈ T) (hfT : ∀ p : P, f.1.1 (x * (p : G)) ≠ 0 → x * (p : G) ∈ T) :
    resInd σ H hH τ E hE f ∈ cIndSpace H τ := by sorry
