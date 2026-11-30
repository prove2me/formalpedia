-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTypeCone.k_types_in_weight_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T18:55:45.417473+00:00
-- url     : https://prove2.me/submissions/31e0f5d0-bf3e-423d-ab4b-b05389aacf8c

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
import Theorems.hex_1d.hex_a6.Thm_GlobalTheory_CompanionTheory_KTypeCone_lift_highest
import Theorems.hex_93.hex_70.Thm_GlobalTheory_CompanionTheory_KTypeCone_y_ext
import Theorems.hex_5c.hex_22.Thm_GlobalTheory_CompanionTheory_KTypeCone_kF_sumF
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_CompanionTheory_KTypeCone_hwSp_snd
import Theorems.hex_4d.hex_b7.Thm_GlobalTheory_CompanionTheory_KTypeCone_hwSp_mk
import Theorems.hex_de.hex_41.Thm_GlobalTheory_CompanionTheory_KTypeCone_admissible_direct_sum_cone
import Theorems.hex_9b.hex_a9.Thm_GlobalTheory_CompanionTheory_KTypeCone_kpair_mem
import Theorems.hex_c7.hex_62.Thm_GlobalTheory_CompanionTheory_KTypeCone_exists_pair_of_mem_alg
import Theorems.hex_30.hex_54.Thm_GlobalTheory_CompanionTheory_KTypeCone_dsum_mem_alg
import Theorems.hex_ef.hex_c1.Thm_GlobalTheory_CompanionTheory_KTypeCone_genN_stable
import Theorems.hex_de.hex_65.Thm_GlobalTheory_CompanionTheory_KTypeCone_first_summand_zero
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.KTypeCone
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel KHighest)
namespace GlobalTheory.CompanionTheory.KTypeCone
theorem _root_.solution : KTypeGenerationHighest := by
  intro hM n lam hlam lev hlev V _ _ E1 E2 hp hadm M hMn v hv hv0 ν x hx hx0 ⟨a, ha, hax⟩
  have hY := admissible_direct_sum_cone hadm M hMn
  set A := pairAlg E1 E2 M.F1 M.F2 with hA
  set vf : WithLp 2 (V × M.W) := WithLp.toLp 2 (v, M.f) with hvf
  have hvfh : vf ∈ hwSp (sumF E1 M.F1) (sumF E2 M.F2) (muQ lam lev) := hwSp_mk hv M.hw
  have hvf0 : vf ≠ 0 := fun h => hv0 (congrArg (fun z : WithLp 2 (V × M.W) => z.ofLp.1) h)
  have hmult : ∀ w ∈ hwSp (sumF E1 M.F1) (sumF E2 M.F2) (muQ lam lev), w ∈ genN A vf → ∃ c : ℂ, w = c • vf := by
    rintro w hw ⟨p, hpA, rfl⟩
    exact hM n lam hlam lev hlev _ _ _ hY vf _ hvfh hw hvf0 ⟨dsum p, dsum_mem_alg hpA, rfl⟩
  obtain ⟨a2, ha2⟩ := exists_pair_of_mem_alg (F1 := M.F1) (F2 := M.F2) ha
  have hm : dsum (a, a2) vf ∈ genN A vf := ⟨_, ha2, rfl⟩
  obtain ⟨S', hfd, hmem, hst⟩ := hY.locFin (dsum (a, a2) vf)
  haveI := hfd
  let S : Submodule ℂ (WithLp 2 (V × M.W)) := S' ⊓ genN A vf
  haveI : FiniteDimensional ℂ S := Submodule.finiteDimensional_inf_left S' _
  have hSst : ∀ i j, ∀ w ∈ S, kF (sumF E1 M.F1) (sumF E2 M.F2) i j w ∈ S := fun i j w hw =>
    ⟨hst i j w hw.1, by rw [kF_sumF]; exact genN_stable (kpair_mem i j) hw.2⟩
  have hπm : fstL (dsum (a, a2) vf) = x := hax
  obtain ⟨y, hyS, hyx, hyh⟩ := lift_highest hY.unitK hSst fstL (kF E1 E2)
    (fun i j y => by rw [kF_sumF]; rfl) (m := dsum (a, a2) vf) (ν := ν) ⟨hmem, hm⟩ (by rw [hπm]; exact hx)
  rw [hπm] at hyx
  have hyw : y.ofLp.2 ∈ hwSp M.F1 M.F2 ν := hwSp_snd (E1 := E1) (E2 := E2) hyh
  refine M.cone ν _ hyw fun h0 => hx0 ?_
  have hye : y = WithLp.toLp 2 (x, 0) := y_ext hyx h0
  exact first_summand_zero hp hY.unitK hY.locFin hv M.ne hmult (hye ▸ hyS.2)
end GlobalTheory.CompanionTheory.KTypeCone
