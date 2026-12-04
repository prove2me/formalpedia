-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LatOKElem.mem_sub_of_root
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:45:49.203516+00:00
-- url     : https://prove2.me/submissions/30907124-ab2c-41b3-ab53-89cf00534549

import Mathlib
import Definitions.hex_77.hex_de.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LevelChainValuations_LatCDefs
import Definitions.hex_9a.hex_15.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegerMemLatticeSubBound
import Theorems.hex_1c.hex_15.Thm_GlobalTheory_CompanionTheory_LatOKElem_exists_root
import Theorems.hex_95.hex_34.Thm_GlobalTheory_CompanionTheory_LatOKElem_root_unique
import Theorems.hex_ff.hex_68.Thm_GlobalTheory_CompanionTheory_LatOKElem_div_mem_sub
import Theorems.hex_2d.hex_f3.Thm_GlobalTheory_CompanionTheory_UnitRoot_exists_root
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_d3.hex_3d.Thm_GroundTheory_PAdicHodge_IsAdicSum_sub
import Theorems.hex_74.hex_4e.Thm_GroundTheory_PAdicHodge_seriesEval_X
import Theorems.hex_9d.hex_7b.Thm_GroundTheory_PAdicHodge_tiltMap_algebraMap
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.PAdicHodge.seriesEval_X
attribute [local simp] GroundTheory.PAdicHodge.tiltMap_algebraMap
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
open GroundTheory.PAdicHodge Formalism.Per6 DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb CrystallineSemistableComparison.Pb.Lat
open Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LatOKElem
variable {W B : Type} [CommRing W] [CommRing B] [Algebra ℚ B] (f : W →+* B) (ξ : W)
namespace GlobalTheory.CompanionTheory.LatOKElem
theorem _root_.solution (l M c m : ℕ) (hl : l ≠ 0) (hM : 2 * c ≤ M) (hnil : f ξ ^ m = 0)
    (E : W[X]) (a v w e : W) (α : B) (hα : (E.map f).eval α = 0)
    (hαa : α - f a ∈ Ideal.span {f ξ}) (hEa : E.eval a = ξ * e)
    (huv : E.derivative.eval a * v = (l : W) ^ c + ξ * w) : α ∈ sub f ξ l M := by
  have hlq : (l : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hl
  have hlB : IsUnit (l : B) := by
    have h1 : (l : B) = algebraMap ℚ B (l : ℚ) := (map_natCast _ l).symm
    rw [h1]; exact (IsUnit.mk0 _ hlq).map _
  set y0 : B := ((l : ℚ) ^ (2 * c))⁻¹ • f ξ with hy0
  have hTy : (l : B) ^ (2 * c) * y0 = f ξ := by
    have h1 : (l : B) = algebraMap ℚ B (l : ℚ) := (map_natCast _ l).symm
    rw [hy0, Algebra.smul_def, h1, ← map_pow, ← mul_assoc, ← map_mul,
      mul_inv_cancel₀ (pow_ne_zero _ hlq), map_one, one_mul]
  have hym : y0 ^ m = 0 := by rw [hy0, _root_.smul_pow, hnil, smul_zero]
  let g : W →+* A f ξ l M := ofW f ξ l M
  let i : A f ξ l M →+* B := ι f ξ l M
  have hi : Function.Injective i := ι_injective f ξ l M
  have hig : ∀ x, i (g x) = f x := fun _ => rfl
  let yR : A f ξ l M := ⟨y0, div_mem_sub f ξ l M c hl hM⟩
  have hiy : i yR = y0 := rfl
  have hξ' : g ξ = ((l : A f ξ l M) ^ c) ^ 2 * yR := by
    apply hi
    simp only [map_mul, map_pow, map_natCast, hig, hiy]
    rw [← pow_mul, mul_comm c 2, hTy]
  have heval : ∀ (P : W[X]) (x : W), (P.map g).eval (g x) = g (P.eval x) := fun P x => by
    rw [Polynomial.eval_map, Polynomial.eval₂_at_apply]
  obtain ⟨z, hz⟩ := exists_root (E.map g) (g a) ((l : A f ξ l M) ^ c) yR (g v) (g e) (g w) m
    (hi (by rw [map_pow, hiy, hym, map_zero]))
    (by
      rw [Polynomial.derivative_map, heval, ← map_mul, huv, map_add, map_mul, map_pow, map_natCast,
        hξ']
      ring)
    (by rw [heval, hEa, map_mul, hξ'])
  set b : A f ξ l M := g a + (l : A f ξ l M) ^ c * yR * z with hb
  have hmap : E.map f = (E.map g).map i := by rw [Polynomial.map_map]; rfl
  have hβ : (E.map f).eval (i b) = 0 := by
    rw [hmap, Polynomial.eval_map, Polynomial.eval₂_at_apply, hz, map_zero]
  have hu : IsUnit ((E.map f).derivative.eval (f a)) := by
    rw [Polynomial.derivative_map, Polynomial.eval_map, Polynomial.eval₂_at_apply]
    have h1 : f (E.derivative.eval a) * f v = (l : B) ^ c + f ξ * f w := by
      rw [← map_mul, huv, map_add, map_mul, map_pow, map_natCast]
    have hn : IsNilpotent (f ξ * f w) := ⟨m, by rw [mul_pow, hnil, zero_mul]⟩
    have h2 : IsUnit (f (E.derivative.eval a) * f v) := by
      rw [h1]; exact hn.isUnit_add_left_of_commute (hlB.pow c) (Commute.all _ _)
    exact isUnit_of_mul_isUnit_left h2
  have hn1 : IsNilpotent (α - f a) := by
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton.1 hαa
    exact ⟨m, by rw [hr, mul_pow, hnil, zero_mul]⟩
  have hn2 : IsNilpotent (i b - f a) := by
    have e1 : i b - f a = y0 * ((l : B) ^ c * i z) := by
      rw [hb, map_add, map_mul, map_mul, map_pow, map_natCast, hig, hiy]; ring
    exact ⟨m, by rw [e1, mul_pow, hym, zero_mul]⟩
  have hαb := root_unique (E.map f) (f a) α (i b) hα hβ hu hn1 hn2
  rw [hαb]
  exact b.2
end GlobalTheory.CompanionTheory.LatOKElem
