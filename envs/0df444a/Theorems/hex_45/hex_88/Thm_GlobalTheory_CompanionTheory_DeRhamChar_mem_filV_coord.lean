-- Prove2me | Theorems.hex_45.hex_88.Thm_GlobalTheory_CompanionTheory_DeRhamChar_mem_filV_coord
-- name    : GlobalTheory.CompanionTheory.DeRhamChar.mem_filV_coord
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:33:21.79414+00:00
-- url     : https://prove2.me/theorems/4588963d-40b8-5365-bc4c-a61f6d7be457
-- title:
--   De Rham Char: mem fil V coord
-- statement:
--   The De Rham Char construction uses the mem fil V coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneNotMemFilOne.lean#L79-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/OneNotMemFilOne.lean#L79-L99

import Mathlib
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
import Definitions.hex_0a.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EventuallyClosedOfDictClosed
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_c3.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsUnitDetEmbMat
import Definitions.hex_75.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneNotMemFilOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DeRhamChar
open Module TensorProduct Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cmp.JumpDict GlobalTheory.Cmp.SmallJumps
open scoped Classical
variable {G : Type} [Group G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    (PD : PeriodData G Qp K₀ K B BdR)
    {LL Om : Type} [Field LL] [Algebra Qp LL] [Field Om] [Algebra Qp Om] [Algebra Om BdR]
    [IsScalarTower Qp Om BdR]
    (act : G →* (Om ≃ₐ[Qp] Om))
variable [FiniteDimensional Qp LL] [Algebra.IsSeparable Qp LL] [IsAlgClosed Om]

theorem GlobalTheory.CompanionTheory.DeRhamChar.mem_filV_coord (hOm : ∀ x : Om, algebraMap Om BdR x ∈ PD.Fil 0) (a : ℤ)
    (z : (Fin 1 → LL) ⊗[Qp] BdR) :
    z ∈ FilV PD (LL := LL) (V := Fin 1 → LL) a ↔ ∀ σ : LL →ₐ[Qp] Om, ev σ z ∈ PD.Fil a := by sorry
