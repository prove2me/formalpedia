-- Prove2me | solution 1 for GlobalTheory.TypeAsm.StabRat.inN_conj
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T21:53:42.837428+00:00
-- url     : https://prove2.me/submissions/fd99d4d7-ec58-48ef-8575-f97901408ed9

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_4b.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagToFrameOfNonzeroLevelIsotropicEq
import Theorems.hex_82.hex_bd.Thm_GlobalTheory_TypeAsm_StabRat_xa_map
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.StabRat
open Formalism.HermitianLatticeCounting.S6
variable {K V : Type} [Field K] [StarRing K] [AddCommGroup V] [Module K V] {H : HermSpace K V} {r : ℕ}
theorem solution {F G : FlagD H r} (g : V ≃ₗ[K] V) (hg : ∀ x y, H.B (g x) (g y) = H.B x y)
    (he : ∀ a, G.e a = g (F.e a)) (n : V ≃ₗ[K] V) :
    G.InN (n : V →ₗ[K] V) ↔ F.InN ((g⁻¹ * n * g : V ≃ₗ[K] V) : V →ₗ[K] V) := by
  have hc : ∀ x, (g⁻¹ * n * g) x = g.symm (n (g x)) := fun x => rfl
  have hX := xa_map g he
  unfold FlagD.InN FlagD.X
  simp only [LinearEquiv.coe_coe, hc]
  constructor
  · rintro ⟨h1, -, h3, h4⟩
    refine ⟨fun x y => ?_, (g⁻¹ * n * g).bijective, fun a => ?_, fun y hy => ?_⟩
    · rw [← hg (g.symm (n (g x))), LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, h1, hg]
    · have := h3 a
      rw [he, hX, Submodule.mem_map_equiv, map_sub, LinearEquiv.symm_apply_apply] at this
      exact this
    · have := h4 (g y) fun a => by rw [he, hg, hy]
      rw [hX, Submodule.mem_map_equiv, map_sub, LinearEquiv.symm_apply_apply] at this
      exact this
  · rintro ⟨h1, -, h3, h4⟩
    refine ⟨fun x y => ?_, n.bijective, fun a => ?_, fun y hy => ?_⟩
    · have := h1 (g.symm x) (g.symm y)
      simp only [LinearEquiv.apply_symm_apply] at this
      rw [← hg (g.symm (n x)), ← hg (g.symm x)] at this
      simpa only [LinearEquiv.apply_symm_apply] using this
    · rw [he, hX, Submodule.mem_map_equiv, map_sub, LinearEquiv.symm_apply_apply]
      exact h3 a
    · have hy' : ∀ a : Fin r, H.B (F.e a.castSucc) (g.symm y) = 0 := fun a => by
        rw [← hg, LinearEquiv.apply_symm_apply, ← he, hy]
      have := h4 (g.symm y) hy'
      rw [LinearEquiv.apply_symm_apply] at this
      rw [hX, Submodule.mem_map_equiv, map_sub]
      exact this
