-- Prove2me | solution 1 for PositivityTheory.RgUd.Prod.Pos2.isTop_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:20:09.047669+00:00
-- url     : https://prove2.me/submissions/d2910cbe-251a-4bc3-8620-dce28a51b7e4

import Definitions.hex_e8.hex_f4.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_TopProdD
import Definitions.hex_39.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LeibnizOrderOfExactSequences
import Definitions.hex_fc.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsNontrivialDerivative
import Definitions.hex_73.hex_f8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetIteratedPhiEquivStatement
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_85.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdjacentQuotientOfTwoSegment
import Definitions.hex_45.hex_06.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCIndValue
import Definitions.hex_4e.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivOfRangeEq
import Definitions.hex_1e.hex_d7.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_BernsteinZelevinskyGL_TopAdm
import Definitions.hex_f9.hex_f8.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CentralProducts_SubquotientBounds_LeOfSubsingletonSubQuot
import Theorems.hex_99.hex_17.Thm_Formalism_L2_Theta_ThetaTied_nontrivial
import Theorems.hex_58.hex_40.Thm_GlobalTheory_CompanionTheory_BZCuspPair_isSmooth_resM
import Theorems.hex_b2.hex_0e.Thm_GlobalTheory_CompanionTheory_BZMirDer_NonZero_exists_derivative_nontrivial
import Theorems.hex_87.hex_8d.Thm_GlobalTheory_T_twisted_jacquet_iterated_phi_equiv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.BZMir.Leib
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.Prod PositivityTheory.RgUd.Prod.Pos2
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace PositivityTheory.RgUd.Prod.Pos2
theorem _root_.solution (ψ : AddChar k Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) {r : ℕ} (π : GRep k r)
    (hs : IsSmooth π.ρ) [Nontrivial π.V] {h : ℕ} (T : IsTop ψ π h) (hr : 0 < r) : 1 ≤ h := by
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  obtain ⟨n0, hn0, hnt⟩ := GlobalTheory.CompanionTheory.BZMirDer.NonZero.exists_derivative_nontrivial k ψ hc h1 m π.V
    (resM k π.ρ).ρ (GlobalTheory.CompanionTheory.BZCuspPair.isSmooth_resM hs) inferInstance
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hn0
  obtain ⟨E⟩ := GlobalTheory.T.twisted_jacquet_iterated_phi_equiv k ψ n0 j (resM k π.ρ)
  by_contra hlt
  have hsub := T.2.2 n0 (j + 1) rfl (by omega)
  have : Nontrivial (TwJacquet (iterPhi k ψ j (resM k π.ρ)).ρ (MirUin k n0) 1) := @Equiv.nontrivial _ _ E.toEquiv hnt
  exact not_nontrivial_iff_subsingleton.2 hsub this
end PositivityTheory.RgUd.Prod.Pos2
