-- Prove2me | solution 1 for Formalism.L2.KerInert.orthBasisExists_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T18:29:09.672887+00:00
-- url     : https://prove2.me/submissions/d7af8f81-124b-4602-8dbb-6c36edea6933

import Definitions.hex_86.hex_9c.Def_Formalism_LocalToGlobal_InertKernelTheory_StatementJets
import Definitions.hex_a3.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_DefsMM
import Definitions.hex_9b.hex_cb.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntTens
import Definitions.hex_c5.hex_4b.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntPull
import Definitions.hex_35.hex_b7.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_IntEasy
import Definitions.hex_9c.hex_41.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_JetsOrth
import Theorems.hex_34.hex_b2.Thm_Formalism_L2_KerInert_OrthonormalJets_locBasis_push
import Theorems.hex_ed.hex_eb.Thm_Formalism_L2_KerInert_OrthonormalJets_ortho_push
import Theorems.hex_1a.hex_9b.Thm_Formalism_L2_KerInert_IntTens_locBasis_bB
import Theorems.hex_f1.hex_a6.Thm_Formalism_L2_KerInert_IntTens_orth_bB
import Theorems.hex_d3.hex_f8.Thm_Formalism_L2_KerInert_pairing_fact
import Theorems.hex_8b.hex_0d.Thm_Formalism_L2_Th1_A_CubeR_lift


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker OrthonormalJets
namespace Formalism.L2.KerInert
theorem _root_.solution (hG : GlobONB) (hW : WeakApprox) : OrthBasisExists := by
  intro D p _ hp5 hin N N' L L' hA
  obtain ⟨n, rfl⟩ := hA.1
  obtain ⟨n', rfl⟩ := hA.2.1
  have hQ : Algebra.IsAlgebraic ℚ Formalism.MainNotions.TaylorLogMetric.Qbar := algebraicClosure.isAlgebraic ℚ ℂ
  let lam : Formalism.MainNotions.TaylorLogMetric.Qbar →+* ℂ_[p] :=
    (IsAlgClosed.lift (R := ℚ) (S := Formalism.MainNotions.TaylorLogMetric.Qbar) (M := ℂ_[p])).toRingHom
  obtain ⟨r, b, hloc, hon, -⟩ := hG D p hp5 hin lam
  have hlocN := IntTens.locBasis_bB (IntTens.eTwo n') (IntTens.eTwo n) p b hloc
  have honN := IntTens.orth_bB (IntTens.eTwo n') (IntTens.eTwo n) b hon
  obtain ⟨γ, γ', M, M', -, hM, hM', rfl, rfl⟩ := hW D p hp5 hin _ _ L L' hA
  have hlocM := (pairing_fact D ⊥ 0 p _ _ _ M _ M' hM hM').1 _ _ hlocN
  letI := D.host.cmStar
  have h1 : (γ : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E) * star (γ : Matrix _ _ D.host.E) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 γ.2
  have h2 : star (γ : Matrix (Fin (n + n)) (Fin (n + n)) D.host.E) * (γ : Matrix _ _ D.host.E) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 γ.2
  have h3 : (γ' : Matrix (Fin (n' + n')) (Fin (n' + n')) D.host.E) * star (γ' : Matrix _ _ D.host.E) = 1 :=
    Matrix.mem_unitaryGroup_iff.1 γ'.2
  have h4 : star (γ' : Matrix (Fin (n' + n')) (Fin (n' + n')) D.host.E) * (γ' : Matrix _ _ D.host.E) = 1 :=
    Matrix.mem_unitaryGroup_iff'.1 γ'.2
  exact ⟨_, _, locBasis_push p _ _ h1 h2 h3 h4 M M' _ hlocM, ortho_push _ _ h2 h4 _ honN⟩
end Formalism.L2.KerInert
