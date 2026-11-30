-- Prove2me | solution 1 for GlobalTheory.SplitScalar.isLatVac_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:38:34.637744+00:00
-- url     : https://prove2.me/submissions/191b921b-2931-4e8a-9c88-4cd023002b9f

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_0e.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_NotMemSpanOfCommute
import Theorems.hex_f1.hex_34.Thm_GlobalTheory_SplitScalar_isHalf_smul
import Theorems.hex_88.hex_de.Thm_GlobalTheory_SplitScalar_isHalf_add
import Theorems.hex_68.hex_3e.Thm_GlobalTheory_SplitScalar_half_orth
import Theorems.hex_24.hex_ec.Thm_GlobalTheory_SplitScalar_sum_reps_invariant
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_13.hex_3c.Thm_GlobalTheory_SplitScalar_heisO_comm
import Theorems.hex_36.hex_c2.Thm_GlobalTheory_SplitScalar_heisO_heisO
import Theorems.hex_31.hex_f6.Thm_GlobalTheory_SplitScalar_heisO_sum
import Theorems.hex_a6.hex_d2.Thm_GlobalTheory_SplitScalar_isHalf_iff
import Theorems.hex_b6.hex_6b.Thm_GlobalTheory_SplitScalar_isSplitIdem_conj
import Theorems.hex_2e.hex_4b.Thm_GlobalTheory_SplitScalar_symplOH_add_left
import Theorems.hex_c4.hex_f8.Thm_GlobalTheory_SplitScalar_symplOH_add_self


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SplitScalar
open scoped ComplexOrder
variable {D : D7} {ψ : AddChar (AF D.host.F) ℂ} {S T : HSp D}
namespace GlobalTheory.SplitScalar
theorem _root_.solution {Λ Λ' : AddSubgroup (WO S T)} {e : AE D} (he : IsSplitIdem D e)
    (hd : ∀ u ∈ Λ', ∀ u' ∈ Λ', ψ (symplO S T u u') = 1)
    (hst : ∀ u ∈ Λ', e • u ∈ Λ') (hst' : ∀ u ∈ Λ', cA D e • u ∈ Λ')
    (hoff : ∀ u ∈ Λ', (1 - (e + cA D e)) • u ∈ Λ) {R R' : Finset (WO S T)}
    (hR : ∀ u ∈ R, u ∈ Λ' ∧ IsHalf e u) (hRu : ∀ u ∈ Λ', IsHalf e u → ∃! v, v ∈ R ∧ u - v ∈ Λ)
    (hR' : ∀ u ∈ R', u ∈ Λ' ∧ IsHalf (cA D e) u) (hRu' : ∀ u ∈ Λ', IsHalf (cA D e) u → ∃! v, v ∈ R' ∧ u - v ∈ Λ)
    {f : WO S T → ℂ} (hf : IsLatVac (heisO ψ S T) Λ f) :
    IsLatVac (heisO ψ S T) Λ' (∑ u ∈ R, ∑ u' ∈ R', heisO ψ S T u (heisO ψ S T u' f)) := by
  have he' := isSplitIdem_conj he
  have hF : (∑ u ∈ R, ∑ u' ∈ R', heisO ψ S T u (heisO ψ S T u' f)) =
      ∑ u ∈ R, heisO ψ S T u (∑ u' ∈ R', heisO ψ S T u' f) :=
    Finset.sum_congr rfl fun u _ => (heisO_sum ψ S T u R' _).symm
  rw [hF]

  have pass : ∀ (Q : Finset (WO S T)) (G : WO S T → ℂ), (∀ u ∈ Q, u ∈ Λ') → ∀ d ∈ Λ', heisO ψ S T d G = G →
      heisO ψ S T d (∑ u ∈ Q, heisO ψ S T u G) = ∑ u ∈ Q, heisO ψ S T u G := by
    intro Q G hQ d hdΛ hG
    rw [heisO_sum]
    refine Finset.sum_congr rfl fun u hu => ?_
    rw [heisO_comm, hd d hdΛ u (hQ u hu), one_smul, hG]
  set G := ∑ u' ∈ R', heisO ψ S T u' f with hGdef
  set F := ∑ u ∈ R, heisO ψ S T u G with hFdef
  have hA : ∀ a ∈ Λ', IsHalf e a → heisO ψ S T a F = F := fun a ha hae =>
    sum_reps_invariant he hR hRu
      (fun d hdΛ hdΛ' hde => pass R' f (fun u hu => (hR' u hu).1) d hdΛ' (hf.2 e he d hdΛ hde)) ha hae
  have hB : ∀ b ∈ Λ', IsHalf (cA D e) b → heisO ψ S T b F = F := fun b hb hbe =>
    pass R G (fun u hu => (hR u hu).1) b hb
      (sum_reps_invariant he' hR' hRu' (fun d hdΛ _ hde => hf.2 _ he' d hdΛ hde) hb hbe)
  have hC : ∀ d ∈ Λ', heisO ψ S T d f = f → heisO ψ S T d F = F := fun d hdΛ hdf =>
    pass R G (fun u hu => (hR u hu).1) d hdΛ (pass R' f (fun u hu => (hR' u hu).1) d hdΛ hdf)
  have hdec : ∀ u : WO S T, u = e • u + (cA D e • u + (1 - (e + cA D e)) • u) := by
    intro u
    rw [← add_smul, ← add_smul, ← add_assoc, add_sub_cancel, one_smul]
  have hoff' : ∀ u ∈ Λ', (1 - (e + cA D e)) • u ∈ Λ' := by
    intro u hu
    rw [sub_smul, add_smul, one_smul]
    exact sub_mem hu (add_mem (hst u hu) (hst' u hu))
  have key : ∀ u ∈ Λ', heisO ψ S T ((1 - (e + cA D e)) • u) f = f →
      ψ (symplOH S T (e • u) (cA D e • u + (1 - (e + cA D e)) • u)) = 1 →
      ψ (symplOH S T (cA D e • u) ((1 - (e + cA D e)) • u)) = 1 → heisO ψ S T u F = F := by
    intro u hu h0 h1 h2
    have e1 := heisO_heisO ψ S T (cA D e • u) ((1 - (e + cA D e)) • u) F
    rw [h2, one_smul, hC _ (hoff' u hu) h0, hB _ (hst' u hu) (isHalf_smul he'.1 u)] at e1
    have e2 := heisO_heisO ψ S T (e • u) (cA D e • u + (1 - (e + cA D e)) • u) F
    rw [h1, one_smul, ← e1, hA _ (hst u hu) (isHalf_smul he.1 u), ← hdec u] at e2
    exact e2.symm
  have two : ∀ x ∈ Λ', ∀ y ∈ Λ', ψ (symplOH S T (2 • x) y) = 1 := by
    intro x hx y hy
    rw [two_nsmul, symplOH_add_left, symplOH_add_self, hd x hx y hy]
  refine ⟨fun u hu => key _ (nsmul_mem hu 2) ?_ ?_ ?_, fun e₁ he₁ u hu hue => ?_⟩
  · rw [smul_comm]
    exact hf.1 _ (hoff u hu)
  · rw [smul_comm e]
    exact two _ (hst u hu) _ (add_mem (hst' _ (nsmul_mem hu 2)) (hoff' _ (nsmul_mem hu 2)))
  · rw [smul_comm (cA D e)]
    exact two _ (hst' u hu) _ (hoff' _ (nsmul_mem hu 2))
  · have hh : ∀ a : AE D, IsHalf e₁ (a • u) := by
      intro a
      rw [isHalf_iff, smul_comm, (isHalf_iff _ _).1 hue]
    refine key u hu (hf.2 e₁ he₁ _ (hoff u hu) (hh _)) ?_ ?_
    · rw [symplOH, half_orth he₁ (hh _) (isHalf_add (hh _) (hh _)), mul_zero, AddChar.map_zero_eq_one]
    · rw [symplOH, half_orth he₁ (hh _) (hh _), mul_zero, AddChar.map_zero_eq_one]
end GlobalTheory.SplitScalar
