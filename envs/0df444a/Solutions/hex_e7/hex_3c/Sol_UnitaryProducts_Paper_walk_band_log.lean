-- Prove2me | solution 1 for UnitaryProducts.Paper.walk_band_log
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T20:34:22.860555+00:00
-- url     : https://prove2.me/submissions/59ad797e-811e-4420-8d49-508a5418a9af

module
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_47.hex_1f.Def_UnitaryProducts_Walks_TrackedBands
public import Definitions.hex_4f.hex_63.Def_UnitaryProducts_Walks_BandMultiplicity
public import Theorems.hex_78.hex_f3.Thm_UnitaryProducts_Paper_phase_inj
public import Theorems.hex_9e.hex_0d.Thm_UnitaryProducts_Paper_spectrumAvoidsOpenArc_iff_closedArc
public import Theorems.hex_b6.hex_3c.Thm_UnitaryProducts_continuous_log_of_cut
public import Theorems.hex_f3.hex_6e.Thm_UnitaryProducts_continuous_spectralBottom
public import Theorems.hex_53.hex_f9.Thm_UnitaryProducts_eq_of_evol_eq
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_04.hex_4f.Thm_UnitaryProducts_isLeast_spectralBottom
public import Theorems.hex_fd.hex_1a.Thm_UnitaryProducts_norm_sub_smul_one_le_of_eigenvalues
public import Theorems.hex_93.hex_2b.Thm_UnitaryProducts_spectrum_evol_image
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self


section
@[expose] public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real Filter
noncomputable section
namespace UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
private theorem spectrum_turn [NeZero d] {A : 𝕄} {α : ℝ}
    (hn : ‖A - ((α + π : ℝ) : ℂ) • 1‖ < π) :
    ∀ x ∈ spectrum ℝ A, x ∈ Ioo α (α + 2 * π) := by
  intro x hx
  have hm : x-(α+π) ∈ spectrum ℝ (A-algebraMap ℝ 𝕄 (α+π)) := by
    rw [← spectrum.sub_singleton_eq]
    exact ⟨x,hx,α+π,Set.mem_singleton _,rfl⟩
  have hh : |x-(α+π)|<π := (spectrum.norm_le_norm_of_mem hm).trans_lt
    (by simpa only [Algebra.algebraMap_eq_smul_one,Complex.coe_smul] using hn)
  exact ⟨by linarith [(abs_lt.mp hh).1],by linarith [(abs_lt.mp hh).2]⟩
private theorem turn_bottom [NeZero d] {A U : 𝕄} (hA : A.IsHermitian) {α β g ϑ : ℝ}
    (hU : spectrum ℂ U = (fun θ : ℝ ↦ Complex.exp (-I*(θ:ℂ))) '' spectrum ℝ A)
    (hopen : ∀ x ∈ spectrum ℝ A, x ∈ Ioo α (α + 2 * π)) (hβ2 : β < α+2 * π)
    (hband : ∃ θ ∈ Ioo α β, Complex.exp (-I*(θ:ℂ)) ∈ spectrum ℂ U)
    (hcomp : ∃ θ ∈ Ioo β (α + 2 * π), Complex.exp (-I*(θ:ℂ)) ∈ spectrum ℂ U)
    (hgap : ∀ x y, x ∈ Ioo α β → y ∈ Ioo β (α + 2 * π) →
      Complex.exp (-I * (x : ℂ)) ∈ spectrum ℂ U → Complex.exp (-I * (y:ℂ)) ∈ spectrum ℂ U →
      g ≤ min (y-x) (2*π-(y-x)))
    (hϑ : ϑ ≤ g) :
    ϑ < 2*π ∧ ∀ x ∈ spectrum ℝ A,
      x ∈ Icc (UnitaryProducts.spectralBottom A) (UnitaryProducts.spectralBottom A+(2*π-ϑ)) := by
  have himg : ∀ x ∈ spectrum ℝ A, Complex.exp (-I * (x : ℂ)) ∈ spectrum ℂ U :=
    fun x hx ↦ hU ▸ ⟨x,hx,rfl⟩
  have hphase : ∀ θ ∈ Ioo α (α + 2 * π),
      Complex.exp (-I*(θ:ℂ)) ∈ spectrum ℂ U → θ ∈ spectrum ℝ A := by
    intro θ hθ hs
    rw [hU] at hs
    obtain ⟨x,hx,hex⟩ := hs
    exact (phase_inj (hopen x hx) hθ hex) ▸ hx
  have hmin := UnitaryProducts.isLeast_spectralBottom hA
  obtain ⟨b,hb,hbs⟩ := hband
  obtain ⟨c,hc,hcs⟩ := hcomp
  have hbm := hphase b ⟨hb.1,hb.2.trans hβ2⟩ hbs
  have hcm := hphase c ⟨hb.1.trans (hb.2.trans hc.1),hc.2⟩ hcs
  set a := UnitaryProducts.spectralBottom A with ha
  have hab : a < β := (hmin.2 hbm).trans_lt hb.2
  have hal : α < a := (hopen _ hmin.1).1
  have htop : ∀ y ∈ spectrum ℝ A, y ∈ Ioo β (α + 2 * π) → y ≤ a+2*π-ϑ := by
    intro y hy hy'
    have hgy := (hgap a y ⟨hal,hab⟩ hy' (himg _ hmin.1) (himg _ hy)).trans (min_le_right _ _)
    linarith
  have hc' := htop c hcm hc
  refine ⟨by linarith [hc.1],fun x hx ↦ ⟨hmin.2 hx,?_⟩⟩
  rcases le_or_gt x β with h | h
  · linarith [hc.1]
  · have hx' := htop x hx ⟨h,(hopen x hx).2⟩
    linarith
private theorem turn_band [NeZero d] {A U : 𝕄} (hA : A.IsHermitian) {α β g : ℝ}
    (hU : spectrum ℂ U = (fun θ : ℝ ↦ Complex.exp (-I*(θ:ℂ))) '' spectrum ℝ A)
    (hopen : ∀ x ∈ spectrum ℝ A, x ∈ Ioo α (α + 2 * π)) (hβ2 : β < α+2 * π)
    (hβ : Complex.exp (-I*(β:ℂ)) ∉ spectrum ℂ U)
    (hgap : ∀ x y, x ∈ Ioo α β → y ∈ Ioo β (α + 2 * π) →
      Complex.exp (-I * (x : ℂ)) ∈ spectrum ℂ U → Complex.exp (-I * (y:ℂ)) ∈ spectrum ℂ U →
      g ≤ min (y-x) (2*π-(y-x))) :
    α ∉ spectrum ℝ A ∧ β ∉ spectrum ℝ A ∧
    (∀ i j, hA.eigenvalues i ∈ Icc α β → hA.eigenvalues j ∉ Icc α β →
      g ≤ |hA.eigenvalues i-hA.eigenvalues j|) ∧
    (∀ i, hA.eigenvalues i ∈ Icc α β ↔
      ∃ θ ∈ Ioo α β, Complex.exp (-I*(θ:ℂ)) = Complex.exp (-I*(hA.eigenvalues i:ℂ))) := by
  have himg : ∀ x ∈ spectrum ℝ A, Complex.exp (-I * (x : ℂ)) ∈ spectrum ℂ U :=
    fun x hx ↦ hU ▸ ⟨x,hx,rfl⟩
  have hβs : β ∉ spectrum ℝ A := fun h ↦ hβ (himg β h)
  have hαs : α ∉ spectrum ℝ A := fun h ↦ lt_irrefl α (hopen α h).1
  have hin : ∀ x ∈ spectrum ℝ A, x ∈ Icc α β → x ∈ Ioo α β := fun x hx h ↦
    ⟨(hopen x hx).1,lt_of_le_of_ne h.2 (fun e ↦ hβs (e ▸ hx))⟩
  have hout : ∀ x ∈ spectrum ℝ A, x ∉ Icc α β → x ∈ Ioo β (α + 2 * π) := fun x hx h ↦
    ⟨lt_of_not_ge fun hle ↦ h ⟨(hopen x hx).1.le,hle⟩,(hopen x hx).2⟩
  have hmem := hA.eigenvalues_mem_spectrum_real
  refine ⟨hαs,hβs,fun i j hi hj ↦ ?_,fun i ↦ ⟨fun hi ↦ ⟨_,hin _ (hmem i) hi,rfl⟩,?_⟩⟩
  · have hi' := hin _ (hmem i) hi
    have hj' := hout _ (hmem j) hj
    have h := (hgap _ _ hi' hj' (himg _ (hmem i)) (himg _ (hmem j))).trans (min_le_left _ _)
    rw [abs_sub_comm,abs_of_pos (sub_pos.mpr (hi'.2.trans hj'.1))]
    exact h
  · rintro ⟨θ,hθ,he⟩
    rw [← phase_inj ⟨hθ.1,hθ.2.trans hβ2⟩ (hopen _ (hmem i)) he]
    exact ⟨hθ.1.le,hθ.2.le⟩
end UnitaryProducts.Paper
end
end
end

set_option autoImplicit true
@[expose] public section
public section
open scoped Matrix.Norms.L2Operator Pointwise
open Complex Set Real Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper
theorem _root_.solution [NeZero d] (W : ℝ → 𝕄) (α β g : ℝ → ℝ) (ϑ : ℝ)
    (hW : (walk W 1).1) (hWc : ContinuousOn W (Icc (0 : ℝ) 1))
    (hband : trackedCircularBand W α β g) (hϑ : 0 < ϑ)
    (hϑg : ∀ s ∈ Icc (0 : ℝ) 1, ϑ ≤ g s) :
    ∃ a : ℝ → ℝ, spectrumAvoidsOpenArc W ϑ a ∧
      ∀ (Λ : ℝ → 𝕄) (hΛ : ∀ s ∈ Icc (0 : ℝ) 1, (Λ s).IsHermitian),
        (∀ s (hs : s ∈ Icc (0 : ℝ) 1), UnitaryProducts.evol (Λ s) 1 = W s ∧
          ∀ i, (hΛ s hs).eigenvalues i ∈ Icc (a s) (a s+(2*π-ϑ))) →
        ∀ s (hs : s ∈ Icc (0 : ℝ) 1),
          α s ∉ spectrum ℝ (Λ s) ∧ β s ∉ spectrum ℝ (Λ s) ∧
          (∀ i j, (hΛ s hs).eigenvalues i ∈ Icc (α s) (β s) →
            (hΛ s hs).eigenvalues j ∉ Icc (α s) (β s) →
            g s ≤ |(hΛ s hs).eigenvalues i-(hΛ s hs).eigenvalues j|) ∧
          (∀ i, (hΛ s hs).eigenvalues i ∈ Icc (α s) (β s) ↔
            ∃ θ ∈ Ioo (α s) (β s), Complex.exp (-I*(θ:ℂ)) =
              Complex.exp (-I*((hΛ s hs).eigenvalues i:ℂ))) := by
  obtain ⟨hα,-,-,hb⟩ := hband
  let S := Icc (0 : ℝ) 1
  let V : S → unitary 𝕄 := fun s ↦ ⟨W s,Matrix.mem_unitaryGroup_iff'.mpr (hW s s.2)⟩
  have hV : Continuous V := Continuous.subtype_mk hWc.restrict _
  obtain ⟨G,hGc,hG,he⟩ := UnitaryProducts.continuous_log_of_cut V (fun s : S ↦ α s) hV hα.restrict
    (fun s ↦ (hb s s.2).2.2.2.1)
  -- The paper's `a = l`: the least eigenvalue of the cut logarithm (junk `0` off [0, 1],
  -- never read).
  let a : ℝ → ℝ := fun s ↦ if hs : s ∈ S then UnitaryProducts.spectralBottom (G ⟨s,hs⟩) else 0
  have key : ∀ s (hs : s ∈ S), a s = UnitaryProducts.spectralBottom (G ⟨s,hs⟩) :=
    fun s hs ↦ dif_pos hs
  have hac : ContinuousOn a S := by
    rw [continuousOn_iff_continuous_restrict]
    change Continuous (fun s : S ↦ a s)
    rw [show (fun s : S ↦ a s) = (fun s : S ↦ UnitaryProducts.spectralBottom (G s)) from
      funext fun s ↦ dif_pos s.2]
    exact UnitaryProducts.continuous_spectralBottom.comp hGc
  have hGW : ∀ s (hs : s ∈ S), UnitaryProducts.evol (G ⟨s,hs⟩) 1 = W s :=
    fun s hs ↦ (he ⟨s,hs⟩).1
  have hspec : ∀ s (hs : s ∈ S), spectrum ℂ (W s) =
      (fun θ : ℝ ↦ Complex.exp (-I*(θ:ℂ))) '' spectrum ℝ (G ⟨s,hs⟩) := fun s hs ↦ by
    rw [← hGW s hs,UnitaryProducts.spectrum_evol_image (hG _)]
  have hopen : ∀ s (hs : s ∈ S), ∀ x ∈ spectrum ℝ (G ⟨s,hs⟩), x ∈ Ioo (α s) (α s+2 * π) :=
    fun s hs ↦ spectrum_turn (he ⟨s,hs⟩).2
  have hbot : ∀ s (hs : s ∈ S), ϑ < 2*π ∧
      ∀ x ∈ spectrum ℝ (G ⟨s,hs⟩), x ∈ Icc (a s) (a s+(2*π-ϑ)) := by
    intro s hs
    obtain ⟨-,-,hβ2,-,-,hbandW,hcompW,hgapW⟩ := hb s hs
    rw [key s hs]
    exact turn_bottom (hG ⟨s,hs⟩) (hspec s hs) (hopen s hs) hβ2 hbandW hcompW hgapW (hϑg s hs)
  have hϑ2 : ϑ ≤ 2*π := (hbot 0 ⟨le_rfl,zero_le_one⟩).1.le
  refine ⟨a,(spectrumAvoidsOpenArc_iff_closedArc W ϑ a hW hϑ2).mpr ⟨hϑ,hac,fun s hs z hz ↦ ?_⟩,?_⟩
  · rw [hspec s hs] at hz
    obtain ⟨x,hx,rfl⟩ := hz
    exact ⟨x,(hbot s hs).2 x hx,rfl⟩
  · intro Λ hΛ hlog s hs
    have hΛG : Λ s = G ⟨s,hs⟩ := by
      have hw0 : 0 ≤ 2*π-ϑ := by linarith
      have hwπ : (2*π-ϑ)/2 < π := by linarith
      have hGe : ∀ i, (hG ⟨s,hs⟩).eigenvalues i ∈ Icc (a s) (a s+(2*π-ϑ)) :=
        fun i ↦ (hbot s hs).2 _ ((hG _).eigenvalues_mem_spectrum_real i)
      have n1 := UnitaryProducts.norm_sub_smul_one_le_of_eigenvalues (hΛ s hs) hw0 (hlog s hs).2
      have n2 := UnitaryProducts.norm_sub_smul_one_le_of_eigenvalues (hG ⟨s,hs⟩) hw0 hGe
      apply UnitaryProducts.eq_of_evol_eq (α := -(a s+(2*π-ϑ)/2)) (r := (2*π-ϑ)/2) hwπ (hΛ s hs)
        (by simpa only [neg_neg] using n1) (hG _) (by simpa only [neg_neg] using n2)
      rw [(hlog s hs).1,hGW s hs]
    obtain ⟨-,-,hβ2,-,hβW,-,-,hgapW⟩ := hb s hs
    exact turn_band (hΛ s hs) (by rw [hΛG]; exact hspec s hs) (by rw [hΛG]; exact hopen s hs)
      hβ2 hβW hgapW
end UnitaryProducts.Paper
