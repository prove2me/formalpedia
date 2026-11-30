-- Prove2me | Theorems.hex_3f.hex_ac.Thm_GlobalTheory_DenominatorExistenceTwistedOperators_exists_smul_mem_supLattice
-- name    : GlobalTheory.DenominatorExistenceTwistedOperators.exists_smul_mem_supLattice
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T10:30:00.373103+00:00
-- url     : https://prove2.me/theorems/3facf44f-4907-482e-b507-9e3addf506d6
-- title:
--   Denominator Existence Twisted Operators: exists smul mem sup Lattice
-- statement:
--   The Denominator Existence Twisted Operators construction uses the exists smul mem sup Lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSmulMemSupLattice.lean#L62-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsSmulMemSupLattice.lean#L62-L86

import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_86.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSmulMemSupLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.IndefR.Arith
open GlobalTheory GlobalTheory.DenominatorExistenceTwistedOperators

theorem GlobalTheory.DenominatorExistenceTwistedOperators.exists_smul_mem_supLattice (LL Ks WL G : Type) [Field LL] [NumberField LL] [Field Ks] [NumberField Ks]
    [Algebra Ks LL] [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL]
    [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL] (W : (LL →+* ℂ) → Type)
    [(σ : LL →+* ℂ) → NormedAddCommGroup (W σ)] [(σ : LL →+* ℂ) → InnerProductSpace ℂ (W σ)] [Group G]
    (Φ : FormsL LL Ks WL W G) (hspan : Submodule.span Ks (Φ.MK : Set WL) = Φ.WK)
    (la : HeightOneSpectrum (𝓞 Ks)) (f : Φ.WK) (hf : ∀ y : Φ.Pt la, Φ.nrm la y f ≤ 1) :
    ∃ s ∉ la.asIdeal, s • (f : WL) ∈ Φ.MK := by sorry
