-- Prove2me | Theorems.hex_1a.hex_1f.Thm_GlobalTheory_CompanionTheory_FNatProof_pull_square
-- name    : GlobalTheory.CompanionTheory.FNatProof.pull_square
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:44:07.714574+00:00
-- url     : https://prove2.me/theorems/1a1f1bad-b33d-5304-bd63-c884ed3b1223
-- title:
--   FNat Proof: pull square
-- statement:
--   The FNat Proof construction uses the pull square property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeomPtGeomMap.lean#L44-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GeomPtGeomMap.lean#L44-L53

import Mathlib
import Definitions.hex_21.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_KummerCupProducts_EtaleComparisonMapOfFacts
import Definitions.hex_64.hex_a9.Def_BuildAid_D3
import Definitions.hex_7f.hex_ce.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GeomPtGeomMap
import Theorems.hex_e6.hex_c3.Thm_P2M_UpperTheory_Reformulated_B_Yhc2_le_span_singleton_of_forall_mem_eq__73902d423e3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory Limits AlgebraicGeometry Opposite GroundTheory.PAdicHodge CrystallineSemistableComparison CrystallineSemistableComparison.CH CrystallineSemistableComparison.E GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FNatProof
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}

theorem GlobalTheory.CompanionTheory.FNatProof.pull_square {R₁ R₂ R₃ R₄ : Type} [CommRing R₁] [CommRing R₂] [CommRing R₃] [CommRing R₄]
    {C₁ C₂ C₃ C₄ : Type 1} [Category.{0} C₁] [Category.{0} C₂] [Category.{0} C₃] [Category.{0} C₄]
    {F₁ : C₁ ⥤ ModuleCat.{0} R₁} {F₂ : C₂ ⥤ ModuleCat.{0} R₂} {F₃ : C₃ ⥤ ModuleCat.{0} R₃} {F₄ : C₄ ⥤ ModuleCat.{0} R₄}
    {σ₁₂ : R₁ →+* R₂} {σ₂₄ : R₂ →+* R₄} {σ₁₃ : R₁ →+* R₃} {σ₃₄ : R₃ →+* R₄}
    (a : Mor F₁ F₂ σ₁₂) (b : Mor F₂ F₄ σ₂₄) (c : Mor F₁ F₃ σ₁₃) (e : Mor F₃ F₄ σ₃₄) (j : ℕ)
    (h : ∀ z : Cn F₁ j, b.pullC j (a.pullC j z) = e.pullC j (c.pullC j z)) (x : CH.H F₁ j) :
    b.pull j (a.pull j x) = e.pull j (c.pull j x) := by sorry
