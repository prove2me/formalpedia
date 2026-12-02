-- Prove2me | solution 1 for PI.ScRefExists.WB.weil_basis_existence
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:39:52.596516+00:00
-- url     : https://prove2.me/submissions/6a4c59f3-e566-4891-b165-7dc81c68228c

import Mathlib
import Definitions.hex_9a.hex_20.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_WBasis
import Definitions.hex_85.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_HGZeroRight
import Definitions.hex_4e.hex_8a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_PrincipalIdealRingAtPrime
import Definitions.hex_7f.hex_47.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_WeilBasisExistence
import Theorems.hex_d0.hex_07.Thm_PI_ScRefExists_WB_mem_WA
import Theorems.hex_34.hex_0d.Thm_PI_ScRefExists_WB_span_Ap_le
import Theorems.hex_60.hex_71.Thm_PI_ScRefExists_WB_WA_finite
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c9.hex_d5.Thm_PI_ScRefExists_WB_hG_add_right
import Theorems.hex_f3.hex_39.Thm_PI_ScRefExists_WB_hG_smul_right
import Theorems.hex_c5.hex_43.Thm_PI_ScRefExists_WB_hG_sum_right
import Theorems.hex_45.hex_e2.Thm_PI_ScRefExists_WB_hG_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S
open PI.ScRefExists.Sk
open PI PI.ScRefExists PI.ScRefExists.WB
variable (I : Formalism.MainNotions.S.AutInst)
namespace PI.ScRefExists.WB
theorem _root_.solution : WBasis := by
  intro I p r k e f M hp hPID hn hee hff hef hM hMe
  haveI := hPID
  have hfe : ∀ a b, hG I (f a) (e b) = if a = b then 1 else 0 := by
    intro a b
    rw [hG_symm, hef]
    by_cases h : b = a
    · subst h; simp
    · rw [if_neg h, if_neg (Ne.symm h), star_zero]
  let φ : (Fin I.n → I.E) →ₗ[I.E] (Fin r → I.E) × (Fin r → I.E) :=
    { toFun := fun x => (fun a => hG I (e a) x, fun a => hG I (f a) x)
      map_add' := fun x y => by
        refine Prod.ext (funext fun a => ?_) (funext fun a => ?_) <;> simp [hG_add_right]
      map_smul' := fun c x => by
        refine Prod.ext (funext fun a => ?_) (funext fun a => ?_) <;> simp [hG_smul_right] }
  have hφ : ∀ x, x ∈ LinearMap.ker φ ↔ ∀ a, hG I (e a) x = 0 ∧ hG I (f a) x = 0 := by
    intro x
    simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, Prod.ext_iff, funext_iff,
      Prod.fst_zero, Prod.snd_zero, Pi.zero_apply]
    exact ⟨fun h a => ⟨h.1 a, h.2 a⟩, fun h => ⟨fun a => (h a).1, fun a => (h a).2⟩⟩
  have hsurj : Function.Surjective φ := by
    rintro ⟨s, t⟩
    refine ⟨∑ b, (s b • f b + t b • e b), ?_⟩
    refine Prod.ext (funext fun a => ?_) (funext fun a => ?_)
    · simp [φ, hG_sum_right, hG_add_right, hG_smul_right, hef, hee, Prod.fst_sum, Finset.sum_apply]
    · simp [φ, hG_sum_right, hG_add_right, hG_smul_right, hfe, hff, Prod.snd_sum, Finset.sum_apply]
  have hker : Module.finrank I.E (LinearMap.ker φ) = k + 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker φ
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h1
    omega
  have hNZ : NoZeroSMulDivisors (Ap I p) (WA I p r e f) := by
    refine ⟨fun {c x} h => ?_⟩
    have h2 : (c : I.E) • (x : Fin I.n → I.E) = 0 := by
      have := congrArg Subtype.val h
      simpa [smul_Ap] using this
    rcases smul_eq_zero.1 h2 with h3 | h3
    · left; exact Subtype.ext h3
    · right; exact Subtype.ext h3
  haveI := hNZ
  haveI := WA_finite I (p := p) e f
  haveI : Module.Free (Ap I p) (WA I p r e f) := Module.free_of_finite_type_torsion_free'
  have hLI : ∀ {ι : Type} [Fintype ι] (bb : Module.Basis ι (Ap I p) (WA I p r e f)),
      LinearIndependent I.E (fun j => ((bb j : WA I p r e f) : Fin I.n → I.E)) := by
    intro ι _ bb
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    obtain ⟨dd, hdd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 I.E)) Finset.univ g
    choose a ha using fun i => hdd i (Finset.mem_univ i)
    have hsum : ∑ i, (⟨algebraMap (𝓞 I.E) I.E (a i), (Ap I p).algebraMap_mem (a i)⟩ : Ap I p) • bb i = 0 := by
      apply Subtype.ext
      simp only [Submodule.coe_sum, Submodule.coe_smul, smul_Ap, ZeroMemClass.coe_zero]
      have : ∑ i, ((dd : 𝓞 I.E) : I.E) • (g i • ((bb i : WA I p r e f) : Fin I.n → I.E)) = 0 := by
        rw [← Finset.smul_sum, hg, smul_zero]
      rw [← this]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul, ha i, Algebra.smul_def]
      rfl
    have hz := (Fintype.linearIndependent_iff.1 bb.linearIndependent) _ hsum j
    have h0 : algebraMap (𝓞 I.E) I.E (a j) = 0 := congrArg Subtype.val hz
    rw [ha j, Algebra.smul_def] at h0
    rcases mul_eq_zero.1 h0 with h1 | h1
    · exfalso
      have hd0 : (dd : 𝓞 I.E) ≠ 0 := nonZeroDivisors.coe_ne_zero dd
      exact hd0 (by simpa using h1)
    · exact h1
  have hL_le : ∀ y ∈ I.L, y ∈ LA I p := fun y hy => Submodule.subset_span hy
  have hclear : ∀ x : Fin I.n → I.E, ∃ d : 𝓞 I.E, d ≠ 0 ∧ ((d : I.E) • x) ∈ I.L := by
    intro x
    obtain ⟨s, hs⟩ := I.L_fg
    have hx : x ∈ Submodule.span I.E (s : Set (Fin I.n → I.E)) := by
      have h1 : Submodule.span I.E (s : Set (Fin I.n → I.E)) = ⊤ := by
        rw [← I.L_span, ← hs, Submodule.span_span_of_tower]
      rw [h1]; exact Submodule.mem_top
    obtain ⟨c, hc⟩ := (Submodule.mem_span_finset).1 hx
    obtain ⟨dd, hdd⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors (𝓞 I.E)) s c
    choose a ha using hdd
    refine ⟨dd, nonZeroDivisors.coe_ne_zero dd, ?_⟩
    rw [← hc.2, Finset.smul_sum]
    refine Submodule.sum_mem _ fun y hy => ?_
    rw [smul_smul]
    have h2 : ((dd : 𝓞 I.E) : I.E) * c y = algebraMap (𝓞 I.E) I.E (a y hy) := by
      rw [ha y hy, Algebra.smul_def]
    rw [h2, algebraMap_smul]
    exact I.L.smul_mem _ (hs ▸ Submodule.subset_span hy)
  let b := Module.finBasis (Ap I p) (WA I p r e f)
  have hspan : Submodule.span I.E (Set.range fun j => ((b j : WA I p r e f) : Fin I.n → I.E)) =
      LinearMap.ker φ := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact (hφ _).2 ((mem_WA I).mp (b j).2).2
    · intro x hx
      obtain ⟨d, hd, hdx⟩ := hclear x
      have hWA : (d : I.E) • x ∈ WA I p r e f := by
        refine (mem_WA I).mpr ⟨hL_le _ hdx, fun a => ?_⟩
        have := ((hφ x).1 hx) a
        rw [hG_smul_right, hG_smul_right, this.1, this.2, mul_zero]
        exact ⟨rfl, rfl⟩
      have h1 : ((d : I.E) • x) ∈ Submodule.span (Ap I p)
          (Set.range fun j => ((b j : WA I p r e f) : Fin I.n → I.E)) := by
        have hm := b.mem_span (⟨(d : I.E) • x, hWA⟩ : WA I p r e f)
        have := Submodule.apply_mem_span_image_of_mem_span (WA I p r e f).subtype hm
        rwa [← Set.range_comp] at this
      have h2 := span_Ap_le I _ h1
      have hdE : (d : I.E) ≠ 0 := by simpa using hd
      have := Submodule.smul_mem _ ((d : I.E)⁻¹) h2
      rwa [smul_smul, inv_mul_cancel₀ hdE, one_smul] at this
  have hm : Module.finrank (Ap I p) (WA I p r e f) = k + 1 := by
    have h1 := (linearIndependent_iff_card_eq_finrank_span.1 (hLI b))
    rw [Fintype.card_fin] at h1
    unfold Set.finrank at h1
    rw [hspan, hker] at h1
    exact h1
  let b' := b.reindex (finCongr hm)
  refine ⟨fun i => ((b' i : WA I p r e f) : Fin I.n → I.E), fun i => (mem_WA I).mp (b' i).2, hLI b', ?_⟩
  intro x hxL hxo
  have hWA : x ∈ WA I p r e f := (mem_WA I).mpr ⟨hxL, hxo⟩
  have hm2 := b'.mem_span (⟨x, hWA⟩ : WA I p r e f)
  have := Submodule.apply_mem_span_image_of_mem_span (WA I p r e f).subtype hm2
  rwa [← Set.range_comp] at this
end PI.ScRefExists.WB
