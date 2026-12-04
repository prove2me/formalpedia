-- Prove2me | solution 1 for GlobalTheory.HL.ComplAct.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T06:29:58.959616+00:00
-- url     : https://prove2.me/submissions/e0e6e869-a98d-45cf-bf2e-9d0e9a320872

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_8f.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemPerpSpan
import Definitions.hex_49.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SelfDualLatticeUnipotentTranslateStandardStatement
import Definitions.hex_e7.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermInvariantsIndependentOfWitnessesStatement
import Definitions.hex_b2.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFramesComplementUnitaryActsOnTerms
import Theorems.hex_61.hex_c0.Thm_GlobalTheory_HL_ComplAct_mem_smul
import Theorems.hex_3d.hex_62.Thm_GlobalTheory_HL_ComplAct_inv_fix
import Theorems.hex_04.hex_7c.Thm_GlobalTheory_HL_ComplAct_hermitianFrames_complementUnitary_fixes_ME
import Theorems.hex_8f.hex_55.Thm_GlobalTheory_HL_ComplAct_comm
import Theorems.hex_71.hex_b7.Thm_GlobalTheory_HL_ComplAct_termW
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_cc.hex_4d.Thm_GlobalTheory_T_term_invariants_independent_of_witnesses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.ComplAct
open GlobalTheory.HL.Eichler GlobalTheory.HL.StdLat
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable {L : LocE F E} {r k : ℕ} (S : Frames L r k)
variable [IsNonarchimedeanLocalField F] [CharZero F]
namespace GlobalTheory.HL.ComplAct
theorem _root_.solution : ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] (L : LocE F E), ∀ (r k : ℕ) (S : Frames L r k), ∀ (d : S.Datum) (Λ : Submodule L.O S.V), S.IsTerm d Λ → ∀ h ∈ S.H0, S.IsTerm (h • d) (h • Λ) ∧ S.om (h • d) (h • Λ) = S.om d Λ ∧ S.mu (h • Λ) = S.mu Λ ∧ S.M (h • d) (h • Λ) = S.M d Λ ∧ S.sat (h • Λ) = S.sat Λ ∧ S.Fr (h • d) (h • Λ) = S.Fr d Λ := by
  intro F _ _ _ _ _ E _ _ _ L r k S d Λ ⟨⟨n, n'⟩, H⟩ h hh
  obtain ⟨m, m', H', hm, hm'⟩ := termW S H hh
  obtain ⟨a1, a2, a3, -⟩ := GlobalTheory.T.term_invariants_independent_of_witnesses L r k S _ _ _ _ H
  obtain ⟨b1, b2, b3, -⟩ := GlobalTheory.T.term_invariants_independent_of_witnesses L r k S _ _ _ _ H'
  refine ⟨⟨(m, m'), H'⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [a1, b1]
    simp only [Frames.psi, Frames.psi', Frames.psiOf, Frames.coef, hm, hm']
  · unfold Frames.mu
    congr 1
    ext s
    simp only [Subgroup.mem_inf, MulAction.mem_stabilizer_iff]
    refine and_congr_right fun hs => ?_
    rw [smul_smul, comm S hh hs, ← smul_smul, smul_left_cancel_iff]
  · rw [a2, b2]; simp only [hm, hm']
  · ext x
    simp only [Frames.sat, Submodule.mem_inf, Submodule.restrictScalars_mem]
    refine and_congr_left fun hx => ?_
    rw [mem_smul, inv_fix S (hermitianFrames_complementUnitary_fixes_ME S hh x hx)]
  · rw [a3, b3]; simp only [hm, hm']
end GlobalTheory.HL.ComplAct
