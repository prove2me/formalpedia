-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.KTypeCone.admissible_direct_sum_cone
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:53:54.981772+00:00
-- url     : https://prove2.me/submissions/05ff50e3-8fce-496f-891b-88820af052b0

import Mathlib
import Definitions.hex_03.hex_ee.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_MuQMemHarmSet
import Definitions.hex_a5.hex_a3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RealKTypesInCone
import Theorems.hex_93.hex_70.Thm_GlobalTheory_CompanionTheory_KTypeCone_y_ext
import Theorems.hex_a6.hex_56.Thm_GlobalTheory_CompanionTheory_KTypeCone_glRel_sumF
import Theorems.hex_2d.hex_fd.Thm_GlobalTheory_CompanionTheory_KTypeCone_comm_sumF
import Theorems.hex_44.hex_a6.Thm_GlobalTheory_CompanionTheory_KTypeCone_gelA_sumF
import Theorems.hex_c4.hex_d2.Thm_GlobalTheory_CompanionTheory_KTypeCone_barF_sumF
import Theorems.hex_78.hex_26.Thm_GlobalTheory_CompanionTheory_KTypeCone_hwSp_fst
import Theorems.hex_54.hex_ee.Thm_GlobalTheory_CompanionTheory_KTypeCone_hwSp_snd
import Theorems.hex_32.hex_63.Thm_GlobalTheory_CompanionTheory_KTypeCone_unit_sumF
import Theorems.hex_75.hex_bd.Thm_GlobalTheory_CompanionTheory_KTypeCone_locFin_sumF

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
variable {n : ℕ} {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  [NormedAddCommGroup W] [InnerProductSpace ℂ W]
local notation "𝐘" => WithLp 2 (V × W)
namespace GlobalTheory.CompanionTheory.KTypeCone
theorem _root_.solution {lam : Fin n → ℤ} {lev : Fin n → ℕ} {E1 E2 : Fin n → Fin n → Module.End ℂ V}
    (hV : AdmFor lam lev E1 E2) (M : Model lam lev) (hN : ∀ ν, IsSecondTypeWeight lam lev ν → hwSp M.F1 M.F2 ν = ⊥) :
    AdmFor lam lev (sumF E1 M.F1) (sumF E2 M.F2) where
  gl1 := glRel_sumF hV.gl1 M.gl1
  gl2 := glRel_sumF hV.gl2 M.gl2
  comm := comm_sumF hV.comm M.comm
  unitK := unit_sumF hV.unitK M.unitK
  locFin := locFin_sumF hV.locFin M.locFin
  ch1 m x := by
    rw [gelA_sumF]
    exact y_ext (hV.ch1 m _) (M.ch1 m _)
  ch2 m x := by
    rw [barF_sumF, gelA_sumF]
    exact y_ext (hV.ch2 m _) (M.ch2 m _)
  no_second_type_weight ν hν := by
    rw [Submodule.eq_bot_iff]
    intro y hy
    have h1 : y.ofLp.1 = 0 := by
      have := hwSp_fst hy
      rw [hV.no_second_type_weight ν hν] at this
      exact (Submodule.mem_bot ℂ).1 this
    have h2 : y.ofLp.2 = 0 := by
      have := hwSp_snd hy
      rw [hN ν hν] at this
      exact (Submodule.mem_bot ℂ).1 this
    exact y_ext h1 h2
end GlobalTheory.CompanionTheory.KTypeCone
